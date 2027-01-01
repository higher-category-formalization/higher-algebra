module

public import HigherAlgebra.BiCartesian.Bifibered
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
import HigherAlgebra.MarkedSimplicialSet.TensorEnrichment
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter3.MarkedSmallObject
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# The biCartesian model structure on doubly marked simplicial sets

We prove that cofibrations in `DoublyMarkedOver S` induce Kan fibrations on mapping spaces into
`S`-bifibered objects (`fibration_precomp_bifibered`), assemble the `LocalizationData`, and apply
`LocalizationData.exists_modelCategory` to obtain the left proper combinatorial simplicial
biCartesian model structure (`DoublyMarkedOver.exists_modelCategory`, Higher Algebra,
Theorem 4.7.4.10).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open HigherAlgebra (MarkedOver)
open HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsCombinatorialModelCategory IsLeftProper IsSimplicialModelCategory
  MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.BiCartesian.DoublyMarkedOver

variable {S : SSet.{u}}

section Localization

attribute [local instance] HigherToposTheory.KanModelStructure.originalKanModel

/-- Convert a morphism `X ⊗ K ⟶ Z` in `DoublyMarkedOver S` to `forgetCart X ⊗ K ⟶ forgetCart Z`. -/
private def forgetCartTensorMap {X Z : DoublyMarkedOver S} {K : SSet.{u}}
    (f : ((tensor S).obj X).obj K ⟶ Z) :
    ((MarkedOver.tensor (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).obj (forgetCart.obj X)).obj K ⟶
      forgetCart.obj Z :=
  ObjectProperty.homMk (Over.homMk ⟨f.left.hom, fun h ↦ f.left.map_mem_cocart h.1⟩
    (MarkedSSet.hom_ext (baseMap_comp f)))

/-- Inclusion of `Map(X, Z)` into `MarkedOver.mappingSpace (forgetCart X) (forgetCart Z)`. -/
private def toCocartMapRaw (X Z : DoublyMarkedOver S) :
    (X ⟶[SSet.{u}] Z) ⟶ MarkedOver.mappingSpace (forgetCart.obj X) (forgetCart.obj Z) where
  app n := TypeCat.ofHom fun (f : ((tensor S).obj X).obj (stdSimplex.obj n.unop) ⟶ Z) ↦
    forgetCartTensorMap f
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ MarkedOver.hom_ext rfl

/-- Inclusion of `Map(X, Z)` into the coCartesian mapping space `Map(forgetCart X, forgetCart Z)`. -/
private noncomputable def toCocartMap (X Z : DoublyMarkedOver S) :
    (X ⟶[SSet.{u}] Z) ⟶ (forgetCart.obj X ⟶[SSet.{u}] forgetCart.obj Z) :=
  toCocartMapRaw X Z ≫ (MarkedOver.mappingSpaceIso (forgetCart.obj X) (forgetCart.obj Z)).inv

private theorem toCocartMap_app (X Z : DoublyMarkedOver S) (n : SimplexCategoryᵒᵖ)
    (f : ((tensor S).obj X).obj (stdSimplex.obj n.unop) ⟶ Z) :
    (toCocartMap X Z).app n f =
      ((MarkedOver.mappingSpaceIso (forgetCart.obj X) (forgetCart.obj Z)).inv.app n)
        (forgetCartTensorMap f) :=
  rfl

private theorem mono_sset_of_injective {A B : SSet.{u}} (f : A ⟶ B)
    (hf : ∀ n, Function.Injective (f.app n)) : Mono f := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  exact hf n

private theorem sset_hom_ext {A B : SSet.{u}} {f g : A ⟶ B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g :=
  NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ (h n)

private instance mono_toCocartMapRaw (X Z : DoublyMarkedOver S) : Mono (toCocartMapRaw X Z) :=
  mono_sset_of_injective (toCocartMapRaw X Z) fun _ _ _ h ↦
    hom_ext (congrArg (fun k ↦ k.hom.left.hom) h)

private instance mono_toCocartMap (X Z : DoublyMarkedOver S) : Mono (toCocartMap X Z) :=
  mono_comp _ _

private theorem toCocartMap_precomp {A B : DoublyMarkedOver S} (i : A ⟶ B) (Z : DoublyMarkedOver S) :
    precomp i Z ≫ toCocartMap A Z =
      toCocartMap B Z ≫ precomp (forgetCart.map i) (forgetCart.obj Z) := by
  rw [toCocartMap, toCocartMap, ← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc]
  refine sset_hom_ext fun n f ↦ ?_
  change forgetCartTensorMap ((precomp i Z).app n f) =
    ((MarkedOver.mappingSpaceIso (forgetCart.obj A) (forgetCart.obj Z)).hom.app n)
      ((precomp (forgetCart.map i) (forgetCart.obj Z)).app n
        (((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).inv.app n)
          (forgetCartTensorMap f)))
  rw [MarkedOver.mappingSpaceIso_hom_app, ← SSet.yonedaEquiv_symm_comp,
    MarkedOver.tensorHomEquiv_naturality_left]
  have hinv := ConcreteCategory.congr_hom
    (congr_app (MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).inv_hom_id n)
    (forgetCartTensorMap f)
  change ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app n)
      (((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).inv.app n)
        (forgetCartTensorMap f)) = forgetCartTensorMap f at hinv
  rw [MarkedOver.mappingSpaceIso_hom_app] at hinv
  rw [hinv]
  apply MarkedOver.hom_ext
  let fh : B.left.obj ⊗ stdSimplex.obj n.unop ⟶ Z.left.obj := f.left.hom
  change lift (𝟙 _) (snd _ _) ≫ ((fst A.left.obj _ ≫ i.left.hom) ▷ _) ≫ fh =
    (i.left.hom ▷ _) ≫ fh
  rw [← Category.assoc]
  congr 1

private theorem stdSimplex_δ_eq {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ.{u} i = stdSimplex.map (SimplexCategory.δ i) := rfl

private theorem stdSimplex_σ_eq {n : ℕ} (i : Fin (n + 1)) :
    stdSimplex.σ.{u} i = stdSimplex.map (SimplexCategory.σ i) := rfl

private theorem stdSimplex_δ_σ_id {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 _) :
    stdSimplex.δ.{u} i ≫ stdSimplex.σ j = 𝟙 _ := by
  rw [stdSimplex_δ_eq, stdSimplex_σ_eq, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

private theorem yonedaEquiv_stdSimplex_map_comp {m m' : SimplexCategory} {X : SSet.{u}}
    (θ : m' ⟶ m) (f : stdSimplex.obj m ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map θ ≫ f) = X.map θ.op (SSet.yonedaEquiv f) := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (X.map θ.op (SSet.yonedaEquiv f)),
    ← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]

private theorem stdSimplex_const_one :
    stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) =
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  rw [DoublyMarkedSSet.yonedaEquiv_stdSimplex_map, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

private theorem stdSimplex_δ0_σ1 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← stdSimplex_const_one, stdSimplex_δ_eq, stdSimplex_σ_eq, ← Functor.map_comp]
  congr 1
  ext i; fin_cases i <;> rfl

/-- Along a `1`-simplex `h : B ⊗ Δ[1] ⟶ Z` preserving `cocart`, if the target vertex `f₁` preserves
`cart`, then `h` preserves `cart` (and in particular its source vertex `f₀` preserves `cart`). -/
private theorem cart_of_cocart_edge_target {B Z : DoublyMarkedOver S} (hZ : IsBifibered Z)
    (h : ((MarkedOver.tensor (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).obj (forgetCart.obj B)).obj
        Δ[1] ⟶ forgetCart.obj Z)
    (htgt : ∀ e ∈ B.left.cart,
      (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ h.hom.left.hom ∈
        Z.left.cart) :
    ∀ e : (Δ[1] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[1], e ≫ fst B.left.obj Δ[1] ∈ B.left.cart →
      e ≫ h.hom.left.hom ∈ Z.left.cart := by
  let hh : B.left.obj ⊗ Δ[1] ⟶ Z.left.obj := h.hom.left.hom
  have hh_proj : hh ≫ Z.baseMap = fst B.left.obj Δ[1] ≫ B.baseMap :=
    congrArg MarkedSSet.Hom.hom (Over.w h.hom)
  have hvert (x : B.left.obj _⦋0⦌) :
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ hh ∈ Z.left.cart := by
    have hcc : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ hh ∈ Z.left.cocart :=
      h.hom.left.map_mem ⟨show lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ fst B.left.obj Δ[1] ∈
        B.left.cocart by rw [lift_fst]; exact B.left.const_mem_cocart x, trivial⟩
    have hconst : (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ hh) ≫ Z.baseMap =
        SSet.const (B.baseMap.app (op ⦋0⦌) x) := by
      rw [Category.assoc, hh_proj, lift_fst_assoc, SSet.const_comp]
    rw [hZ.2.2.1]
    exact isCartesianEdge_of_isCocartesianEdge_const hZ.1 hZ.2.1 hconst
      (by rwa [hZ.2.2.2] at hcc)
  have hdiag (β : (Δ[1] : SSet.{u}) ⟶ B.left.obj) (hβ : β ∈ B.left.cart) :
      lift β (𝟙 (Δ[1] : SSet.{u})) ≫ hh ∈ Z.left.cart := by
    let τ₂ : (Δ[2] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[1] :=
      lift (stdSimplex.σ (0 : Fin 2) ≫ β) (stdSimplex.σ (1 : Fin 2))
    have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ τ₂ =
        lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ β))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₂, Category.assoc, lift_fst]
        rw [← Category.assoc,
          show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from by
              simp only [stdSimplex_δ_eq, stdSimplex_σ_eq, ← Functor.map_comp]
              congr 1; ext i; fin_cases i <;> rfl,
          Category.assoc, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
          ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · simp only [τ₂, Category.assoc, lift_snd]
        exact stdSimplex_δ_σ_id 2 1 (by ext i; fin_cases i <;> rfl)
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ τ₂ =
        β ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₂, Category.assoc, lift_fst, Category.comp_id]
        rw [← Category.assoc,
          stdSimplex_δ_σ_id (0 : Fin 3) (0 : Fin 2) (by ext i; fin_cases i <;> rfl),
          Category.id_comp]
      · simp only [τ₂, Category.assoc, lift_snd, SSet.comp_const]
        exact stdSimplex_δ0_σ1
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ τ₂ = lift β (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₂, Category.assoc, lift_fst]
        rw [← Category.assoc,
          stdSimplex_δ_σ_id (1 : Fin 3) (0 : Fin 2) (by ext i; fin_cases i <;> rfl),
          Category.id_comp]
      · simp only [τ₂, Category.assoc, lift_snd]
        exact stdSimplex_δ_σ_id 1 1 (by ext i; fin_cases i <;> rfl)
    rw [hZ.2.2.1, ← hd₁, Category.assoc]
    refine (hZ.1.isCartesianEdge_first_iff_long (τ₂ ≫ hh) ?_).1 ?_
    · have h := htgt β hβ; rw [hZ.2.2.1] at h; rw [← Category.assoc, hd₀]; exact h
    · have h := hvert (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ β)); rw [hZ.2.2.1] at h
      rw [← Category.assoc, hd₂]; exact h
  intro e he
  let β := e ≫ fst B.left.obj Δ[1]
  let α := e ≫ snd B.left.obj Δ[1]
  have hα : α = stdSimplex.map (stdSimplex.objEquiv (SSet.yonedaEquiv α)) := by
    apply SSet.yonedaEquiv.injective
    rw [DoublyMarkedSSet.yonedaEquiv_stdSimplex_map, Equiv.symm_apply_apply]
  have he_eq : e = lift β α := by apply CartesianMonoidalCategory.hom_ext <;> simp [β, α]
  change e ≫ hh ∈ Z.left.cart
  rw [he_eq, hα]
  rcases DoublyMarkedSSet.simplex1_hom_cases (stdSimplex.objEquiv (SSet.yonedaEquiv α)) with
    h1 | h1 | h1
  · rw [h1, CategoryTheory.Functor.map_id]; exact hdiag β he
  · rw [h1]
    let τ₁ : (Δ[2] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[1] :=
      lift (stdSimplex.σ (1 : Fin 2) ≫ β) (stdSimplex.σ (0 : Fin 2))
    have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ τ₁ =
        lift β (stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₁, Category.assoc, lift_fst]
        rw [← Category.assoc,
          stdSimplex_δ_σ_id (2 : Fin 3) (1 : Fin 2) (by ext i; fin_cases i <;> rfl),
          Category.id_comp]
      · simp only [τ₁, Category.assoc, lift_snd]
        simp only [stdSimplex_δ_eq, stdSimplex_σ_eq, ← Functor.map_comp]
        congr 1; ext i; fin_cases i <;> rfl
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ τ₁ =
        lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ β))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₁, Category.assoc, lift_fst]
        rw [← Category.assoc,
          show stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) from by
              simp only [stdSimplex_δ_eq, stdSimplex_σ_eq, ← Functor.map_comp]
              congr 1; ext i; fin_cases i <;> rfl,
          Category.assoc, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
          ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · simp only [τ₁, Category.assoc, lift_snd]
        exact stdSimplex_δ_σ_id 0 0 (by ext i; fin_cases i <;> rfl)
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ τ₁ = lift β (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ₁, Category.assoc, lift_fst]
        rw [← Category.assoc,
          stdSimplex_δ_σ_id (1 : Fin 3) (1 : Fin 2) (by ext i; fin_cases i <;> rfl),
          Category.id_comp]
      · simp only [τ₁, Category.assoc, lift_snd]
        exact stdSimplex_δ_σ_id 1 0 (by ext i; fin_cases i <;> rfl)
    rw [hZ.2.2.1, ← hd₂, Category.assoc]
    refine (hZ.1.isCartesianEdge_first_iff_long (τ₁ ≫ hh) ?_).2 ?_
    · have h := hvert (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ β)); rw [hZ.2.2.1] at h
      rw [← Category.assoc, hd₀]; exact h
    · have h := hdiag β he; rw [hZ.2.2.1] at h; rw [← Category.assoc, hd₁]; exact h
  · rw [h1]
    have h2 : lift β (stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))) =
        β ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [lift_snd, Category.assoc, SSet.comp_const]
        exact stdSimplex_const_one
    rw [h2]; exact htgt β he

/-- A cofibration induces Kan fibrations on mapping spaces into `S`-bifibered objects. -/
private theorem fibration_precomp_bifibered {A B Z : DoublyMarkedOver S} (i : A ⟶ B)
    (hi : cofibrations S i) (hZ : IsBifibered Z) : Fibration (precomp i Z) := by
  have := MarkedOver.isLocallyPresentable (S := S) (T := Set.univ) (fun _ ↦ trivial)
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))
  have : HasFiniteLimits (MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))) :=
    hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have hZloc : IsLocal (MarkedOver.leftMarkedAnodyneOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))
      (forgetCart.obj Z) := by
    rw [MarkedOver.isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge (fun _ ↦ trivial)]
    refine ⟨hZ.1.innerFibration, ?_, fun x e _ hx ↦ ?_⟩
    · change Z.left.cocart = _
      rw [hZ.2.2.2]; ext e; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    · obtain ⟨e', h1, h2, h3⟩ :=
        ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hZ.2.1).2
          e x hx.symm
      exact ⟨e', by change e' ∈ Z.left.cocart; rwa [hZ.2.2.2], h1, h2⟩
  have hfib : Fibration (precomp (forgetCart.map i) (forgetCart.obj Z)) :=
    MarkedOver.fibration_precomp (fun _ ↦ trivial) hZloc (forgetCart.map i) hi
  have hkanB : (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z).KanComplex :=
    MarkedOver.kanComplex_mapping (fun _ ↦ trivial) (forgetCart.obj B) hZloc
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  have hfib_hj := (SSet.modelCategoryQuillen.fibration_iff _).1 hfib _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  have sq' : CommSq (u ≫ toCocartMap B Z) (horn (n + 1) k).ι
      (precomp (forgetCart.map i) (forgetCart.obj Z)) (v ≫ toCocartMap A Z) :=
    ⟨by rw [Category.assoc, ← toCocartMap_precomp, ← Category.assoc, sq.w, Category.assoc]⟩
  have : sq'.HasLift := hfib_hj.sq_hasLift sq'
  let l : (Δ[n + 1] : SSet.{u}) ⟶ (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z) := sq'.lift
  let f_l := ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app
      (op ⦋n + 1⦌)) (SSet.yonedaEquiv l)
  let k₀ : Fin (n + 2) := k
  have hk₀_mem : stdSimplex.obj₀Equiv.symm k₀ ∈
      (horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨if k = 0 then ⟨1, by omega⟩ else 0, ?_, ?_⟩
    · split_ifs with h
      · intro heq; rw [h] at heq; exact absurd (congrArg Fin.val heq) (by simp)
      · exact Ne.symm h
    · rintro ⟨x, hx⟩
      have hx' : k = if k = 0 then ⟨1, by omega⟩ else 0 := by
        have h0 : x = 0 := Fin.eq_zero x
        subst h0
        exact hx
      split_ifs at hx' with h
      · rw [h] at hx'; exact absurd (congrArg Fin.val hx') (by simp)
      · exact h hx'
  let v_k : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k₀)
  let v_k' : (Δ[0] : SSet.{u}) ⟶ (horn (n + 1) k : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm k₀, hk₀_mem⟩
  have hvk_ι : v_k' ≫ (horn (n + 1) k).ι = v_k := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
  let preservesCartAt (x : (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z) _⦋0⦌) : Prop :=
    ∀ e ∈ B.left.cart,
      (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app (op ⦋0⦌))
          x).hom.left.hom ∈
      Z.left.cart
  have hpres_at_k : preservesCartAt (SSet.yonedaEquiv (v_k ≫ l)) := by
    have hl_k : v_k ≫ l = v_k' ≫ u ≫ toCocartMap B Z := by
      rw [← hvk_ι, Category.assoc, sq'.fac_left]
    rw [hl_k]
    let g0 : ((tensor S).obj B).obj Δ[0] ⟶ Z := SSet.yonedaEquiv (v_k' ≫ u)
    have hiso : ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app
        (op ⦋0⦌)) (SSet.yonedaEquiv (v_k' ≫ u ≫ toCocartMap B Z)) = forgetCartTensorMap g0 := by
      have : SSet.yonedaEquiv (v_k' ≫ u ≫ toCocartMap B Z) =
          (toCocartMap B Z).app (op ⦋0⦌) g0 := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rw [this, toCocartMap_app]
      exact ConcreteCategory.congr_hom
        (congr_app
          (MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).inv_hom_id (op ⦋0⦌)) _
    intro e he
    rw [hiso]
    exact g0.left.map_mem_cart (show (e ≫ lift _ _) ≫ fst _ _ ∈ B.left.cart by simpa using he)
  have htransfer (γ : (Δ[1] : SSet.{u}) ⟶ (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z))
      (hy : preservesCartAt (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ γ))) :
      preservesCartAt (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ γ)) ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[1], e ≫ fst B.left.obj Δ[1] ∈ B.left.cart →
          e ≫ (((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app (op ⦋1⦌))
            (SSet.yonedaEquiv γ)).hom.left.hom ∈ Z.left.cart := by
    let hγ := ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app (op ⦋1⦌))
      (SSet.yonedaEquiv γ)
    let hγh : B.left.obj ⊗ Δ[1] ⟶ Z.left.obj := hγ.hom.left.hom
    have hface (j : Fin 2) :
        ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app (op ⦋0⦌))
          (SSet.yonedaEquiv (stdSimplex.δ j ≫ γ)) =
        ((MarkedOver.tensor Set.univ).obj (forgetCart.obj B)).map (stdSimplex.δ j) ≫ hγ := by
      have hn := ConcreteCategory.congr_hom
        ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.naturality
          (SimplexCategory.δ j).op) (SSet.yonedaEquiv γ)
      refine Eq.trans ?_ hn
      exact congrArg _ (yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ j) γ)
    have htgt : ∀ e ∈ B.left.cart,
        (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ hγh ∈
          Z.left.cart := by
      intro e he
      have h0 := hy e he
      rw [hface 0] at h0
      have h0' : (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
          (B.left.obj ◁ stdSimplex.δ (0 : Fin 2)) ≫ hγh ∈ Z.left.cart := h0
      have heq : (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
          (B.left.obj ◁ stdSimplex.δ (0 : Fin 2)) =
          e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp]
          congr 1
      rwa [← Category.assoc, heq] at h0'
    have hall := cart_of_cocart_edge_target hZ hγ htgt
    refine ⟨fun e he ↦ ?_, hall⟩
    rw [hface 1]
    change (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (B.left.obj ◁ stdSimplex.δ (1 : Fin 2)) ≫ hγh ∈ Z.left.cart
    have heq : (e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (B.left.obj ◁ stdSimplex.δ (1 : Fin 2)) =
        e ≫ lift (𝟙 B.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.const_comp]
        congr 1
    rw [← Category.assoc, heq]
    exact hall _ (by simpa using he)
  have hpres_all (w : Fin (n + 2)) :
      preservesCartAt
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm w) ≫ l)) := by
    by_cases hwk : w ≤ k₀
    · let θ : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom ⟨fun i ↦ if i = 0 then w else k₀, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map θ = v_k := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex_δ_eq, ← Functor.map_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map,
          Equiv.apply_symm_apply]
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map θ =
          SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm w) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex_δ_eq, ← Functor.map_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map,
          Equiv.apply_symm_apply]
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have := (htransfer (stdSimplex.map θ ≫ l) (by rwa [← Category.assoc, h0])).1
      rwa [← Category.assoc, h1] at this
    · have hkw : k₀ ≤ w := le_of_not_ge hwk
      let θ : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom ⟨fun i ↦ if i = 0 then k₀ else w, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
      let γ : (Δ[1] : SSet.{u}) ⟶ (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z) :=
        stdSimplex.map θ ≫ l
      have hγ1 : stdSimplex.δ (1 : Fin 2) ≫ γ = v_k ≫ l := by
        rw [← Category.assoc]; congr 1
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex_δ_eq, ← Functor.map_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map,
          Equiv.apply_symm_apply]
        apply stdSimplex.objEquiv.injective
        ext i; fin_cases i; rfl
      have hγ0 : stdSimplex.δ (0 : Fin 2) ≫ γ =
          SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm w) ≫ l := by
        rw [← Category.assoc]; congr 1
      let H := horn₂₀.isPushout.{u}
      let d : (horn 2 (0 : Fin 3) : SSet.{u}) ⟶ (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z) :=
        H.desc γ (SSet.const (SSet.yonedaEquiv (v_k ≫ l))) (by
          rw [hγ1, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
      obtain ⟨l₀, hl₀⟩ := SSet.KanComplex.hornFilling d
      let rev : (Δ[1] : SSet.{u}) ⟶ (forgetCart.obj B ⟶[SSet.{u}] forgetCart.obj Z) :=
        stdSimplex.δ (0 : Fin 3) ≫ l₀
      have hrev0 : stdSimplex.δ (0 : Fin 2) ≫ rev = v_k ≫ l := by
        change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ l₀ = _
        have hδ : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1
        rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (0 : Fin 3) 1 (by decide),
          Category.assoc, ← hl₀]
        have : horn₂₀.ι₀₂ ≫ d = SSet.const (SSet.yonedaEquiv (v_k ≫ l)) := H.inr_desc _ _ _
        rw [this, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      have hrev1 : stdSimplex.δ (1 : Fin 2) ≫ rev =
          SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm w) ≫ l := by
        change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ l₀ = _
        have hδ : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          simp only [stdSimplex_δ_eq, ← Functor.map_comp]; congr 1; ext i; fin_cases i; rfl
        rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (0 : Fin 3) 2 (by decide),
          Category.assoc, ← hl₀]
        have : horn₂₀.ι₀₁ ≫ d = γ := H.inl_desc _ _ _
        rw [this, hγ0]
      have := (htransfer rev (by rwa [hrev0])).1
      rwa [hrev1] at this
  let flh : B.left.obj ⊗ Δ[n + 1] ⟶ Z.left.obj := f_l.hom.left.hom
  have hf_cart : ∀ e : (Δ[1] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[n + 1],
      e ≫ fst B.left.obj Δ[n + 1] ∈ B.left.cart → e ≫ flh ∈ Z.left.cart := by
    intro e he
    let α := e ≫ snd B.left.obj Δ[n + 1]
    let θ := stdSimplex.objEquiv (SSet.yonedaEquiv α)
    have hα : stdSimplex.map θ = α := by
      apply SSet.yonedaEquiv.injective
      rw [DoublyMarkedSSet.yonedaEquiv_stdSimplex_map, Equiv.symm_apply_apply]
    have hface : ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.app
        (op ⦋1⦌)) (SSet.yonedaEquiv (stdSimplex.map θ ≫ l)) =
        ((MarkedOver.tensor Set.univ).obj (forgetCart.obj B)).map (stdSimplex.map θ) ≫ f_l := by
      have hn := ConcreteCategory.congr_hom
        ((MarkedOver.mappingSpaceIso (forgetCart.obj B) (forgetCart.obj Z)).hom.naturality θ.op)
        (SSet.yonedaEquiv l)
      refine Eq.trans ?_ hn
      exact congrArg _ (yonedaEquiv_stdSimplex_map_comp θ l)
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map θ ≫ l =
        SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (θ.toOrderHom 1)) ≫ l := by
      rw [← Category.assoc]; congr 1
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex_δ_eq, ← Functor.map_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map,
        Equiv.apply_symm_apply]
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    have htr := (htransfer (stdSimplex.map θ ≫ l) (by rw [h0]; exact hpres_all _)).2
      (lift (e ≫ fst B.left.obj Δ[n + 1]) (𝟙 Δ[1])) (by simpa using he)
    rw [hface] at htr
    have htr' : lift (e ≫ fst B.left.obj Δ[n + 1]) (𝟙 Δ[1]) ≫
        (B.left.obj ◁ stdSimplex.map θ) ≫ flh ∈ Z.left.cart := htr
    have hcomp : lift (e ≫ fst B.left.obj Δ[n + 1]) (𝟙 Δ[1]) ≫
        (B.left.obj ◁ stdSimplex.map θ) = e := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [hα, α]
    rwa [← Category.assoc, hcomp] at htr'
  let f_dm : ((tensor S).obj B).obj Δ[n + 1] ⟶ Z :=
    homMk f_l.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f_l.hom))
      (fun he ↦ hf_cart _ he) (fun he ↦ f_l.hom.left.map_mem ⟨he, trivial⟩)
  let l' : (Δ[n + 1] : SSet.{u}) ⟶ (B ⟶[SSet.{u}] Z) := SSet.yonedaEquiv.symm f_dm
  have hl' : l' ≫ toCocartMap B Z = l := by
    rw [toCocartMap, ← Category.assoc, Iso.comp_inv_eq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact MarkedOver.hom_ext rfl
  refine ⟨⟨⟨l', ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (toCocartMap B Z), Category.assoc, hl']
    exact sq'.fac_left
  · rw [← cancel_mono (toCocartMap A Z), Category.assoc, toCocartMap_precomp,
      ← Category.assoc, hl']
    exact sq'.fac_right

/-- The localization data for the biCartesian model structure on `DoublyMarkedOver S`. -/
private theorem localizationData [HasFiniteColimits (DoublyMarkedOver S)]
    [HasFiniteLimits (DoublyMarkedOver S)]
    {G₁ : MorphismProperty MarkedSSet.{u}} (hG₁' : G₁ ≤ markedAnodyne.{u})
    (hG₁ : G₁.rlp = markedAnodyne.{u}.rlp)
    {G₂ : MorphismProperty MarkedSSet.{u}} (hG₂' : G₂ ≤ leftMarkedAnodyne.{u})
    (hG₂ : G₂.rlp = leftMarkedAnodyne.{u}.rlp) :
    LocalizationData (tensorCotensor S) (cofibrations S)
      ((MorphismProperty.ofHoms fun f : (G₁.inverseImage (Over.forget (sharp.obj S))).toSet ↦
          leftCart.map f.1.hom) ⊔
        (MorphismProperty.ofHoms fun f :
          (G₂.inverseImage (MarkedOver.forgetBase
            (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))).toSet ↦ leftCocart.map f.1.hom)) := by
  refine
    { le := ?_
      fibration_precomp := fun i hi Z hZ ↦
        fibration_precomp_bifibered i hi ((isLocal_iff_isBifibered hG₁ hG₂).1 hZ)
      pushoutTensor_mem := fun i j hi hj ↦ cofibrations_pushoutObjObj hi _
      initial_mem := cofibrations_initial
      eq_rlp_llp := by
        obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation S
        rw [hI, HigherToposTheory.rlp_weakSaturation,
          HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable] }
  rintro A B i (⟨⟨⟨X, Y, f⟩, hf⟩⟩ | ⟨⟨⟨X, Y, f⟩, hf⟩⟩)
  · refine ⟨markedAnodyne_le_cofibrations _ (hG₁' _ hf), fun Z hZ ↦ ?_⟩
    exact HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibration_precomp_leftCart f (hG₁' _ hf) ((isLocal_iff_isBifibered hG₁ hG₂).1 hZ))
  · refine ⟨mono_hom_of_leftMarkedAnodyne (hG₂' _ hf), fun Z hZ ↦ ?_⟩
    exact HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibration_precomp_leftCocart f (hG₂' _ hf)
        ((isLocal_iff_isBifibered hG₁ hG₂).1 hZ))

end Localization

/-- Mapping spaces into an `S`-bifibered object are Kan complexes. -/
theorem kanComplex_mapping_of_isBifibered (A : DoublyMarkedOver S) {Z : DoublyMarkedOver S}
    (hZ : IsBifibered Z) : (A ⟶[SSet.{u}] Z).KanComplex := by
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := DoublyMarkedOver S)
  have : HasFiniteLimits (DoublyMarkedOver S) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (DoublyMarkedOver S) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨G₁, _, -, hG₁_ws⟩ := exists_hasSmallObjectArgument_weakSaturation_eq_markedAnodyne.{u}
  have hG₁' : G₁ ≤ markedAnodyne.{u} := hG₁_ws ▸ HigherToposTheory.le_weakSaturation G₁
  have hG₁ : G₁.rlp = markedAnodyne.{u}.rlp := by
    rw [← hG₁_ws, HigherToposTheory.rlp_weakSaturation]
  obtain ⟨G₂, _, hG₂', hG₂⟩ := exists_generators_leftMarkedAnodyne.{u}
  exact (localizationData hG₁' hG₁ hG₂' hG₂).kanComplex_mapping A Z
    ((isLocal_iff_isBifibered hG₁ hG₂).2 hZ)

/-- Higher Algebra, Theorem 4.7.4.10. For every simplicial set `S`, the category
`DoublyMarkedOver S` of doubly marked simplicial sets over `S` admits a unique left proper
combinatorial simplicial model structure whose cofibrations are the monomorphisms of underlying
simplicial sets and whose weak equivalences are the biCartesian equivalences. -/
theorem exists_modelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (DoublyMarkedOver S), letI := M
      IsCombinatorialModelCategory.{u} (DoublyMarkedOver S) ∧
      IsLeftProper (DoublyMarkedOver S) ∧
      IsSimplicialModelCategory.{u} (DoublyMarkedOver S) ∧
      (∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B), Cofibration α ↔ Mono α.left.hom) ∧
      (∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B), WeakEquivalence α ↔
        ∀ Z : DoublyMarkedOver S, IsBifibered Z → HasSimplicialHomotopyInverse (precomp α Z)) ∧
      (∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B), Fibration α ↔
        ∀ ⦃X Y : DoublyMarkedOver S⦄ (β : X ⟶ Y),
          Mono β.left.hom →
          (∀ Z : DoublyMarkedOver S, IsBifibered Z → HasSimplicialHomotopyInverse (precomp β Z)) →
          HasLiftingProperty β α) ∧
      (∀ Z : DoublyMarkedOver S, IsFibrant Z ↔ IsBifibered Z) := by
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := DoublyMarkedOver S)
  have : HasFiniteLimits (DoublyMarkedOver S) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (DoublyMarkedOver S) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation S
  obtain ⟨G₁, _, -, hG₁_ws⟩ := exists_hasSmallObjectArgument_weakSaturation_eq_markedAnodyne.{u}
  have hG₁' : G₁ ≤ markedAnodyne.{u} := hG₁_ws ▸ HigherToposTheory.le_weakSaturation G₁
  have hG₁ : G₁.rlp = markedAnodyne.{u}.rlp := by
    rw [← hG₁_ws, HigherToposTheory.rlp_weakSaturation]
  obtain ⟨G₂, _, hG₂', hG₂⟩ := exists_generators_leftMarkedAnodyne.{u}
  let G₁' := G₁.inverseImage (Over.forget (sharp.obj S))
  let G₂' := G₂.inverseImage (MarkedOver.forgetBase (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))
  have hsmall₁ : IsSmall.{u} G₁' := by
    let F (a : G₁'.toSet) : Σ g : G₁.toSet, (g.1.right.obj ⟶ S) :=
      ⟨⟨Arrow.mk a.1.hom.left, a.2⟩, a.1.right.hom.hom⟩
    refine ⟨small_of_injective (f := F) ?_⟩
    rintro ⟨⟨⟨X, ⟨⟨⟩⟩, x⟩, ⟨Y, ⟨⟨⟩⟩, y⟩, f⟩, hf⟩ ⟨⟨⟨X', ⟨⟨⟩⟩, x'⟩, ⟨Y', ⟨⟨⟩⟩, y'⟩, f'⟩, hf'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    have h₃ : (⟨X, Y, f.left⟩ : Arrow MarkedSSet.{u}) = ⟨X', Y', f'.left⟩ :=
      congrArg Subtype.val h₁
    obtain ⟨rfl, rfl, h₄⟩ := Comma.mk.inj h₃
    obtain rfl : y = y' := MarkedSSet.hom_ext (eq_of_heq h₂)
    have h₅ : f.left = f'.left := eq_of_heq h₄
    obtain rfl : x = x' := (Over.w f).symm.trans ((congrArg (· ≫ y) h₅).trans (Over.w f'))
    obtain rfl : f = f' := Over.OverMorphism.ext h₅
    rfl
  have hsmall₂ : IsSmall.{u} G₂' := MarkedOver.isSmall_inverseImage_forgetBase G₂
  let J₁ : MorphismProperty (DoublyMarkedOver S) :=
    MorphismProperty.ofHoms fun f : G₁'.toSet ↦ leftCart.map f.1.hom
  let J₂ : MorphismProperty (DoublyMarkedOver S) :=
    MorphismProperty.ofHoms fun f : G₂'.toSet ↦ leftCocart.map f.1.hom
  have : IsSmall.{u} J₁ := MorphismProperty.isSmall_ofHoms _
  have : IsSmall.{u} J₂ := MorphismProperty.isSmall_ofHoms _
  have : IsSmall.{u} (J₁ ⊔ J₂) := ⟨(inferInstance : Small.{u} (J₁.toSet ∪ J₂.toSet : Set _))⟩
  have H := localizationData (S := S) hG₁' hG₁ hG₂' hG₂
  obtain ⟨M, hLeft, hC, hW, hF, hComb, hSimp, hFib⟩ := H.exists_modelCategory I hI
  let := M
  have hW_iff : ∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B), WeakEquivalence α ↔
      ∀ Z : DoublyMarkedOver S, IsBifibered Z → HasSimplicialHomotopyInverse (precomp α Z) := by
    intro A B α
    rw [weakEquivalence_iff, hW, localEquivalences_iff]
    refine forall_congr' fun Z ↦ ?_
    rw [isLocal_iff_isBifibered hG₁ hG₂]
    refine imp_congr_right fun hZ ↦ ?_
    have hZ' : IsLocal (J₁ ⊔ J₂) Z := (isLocal_iff_isBifibered hG₁ hG₂).2 hZ
    have := H.kanComplex_mapping A Z hZ'
    have := H.kanComplex_mapping B Z hZ'
    exact isIso_toKanHomotopyCategory_map_iff_of_kan (precomp α Z)
  refine ⟨M, hComb, hLeft, ⟨_, hSimp⟩, fun A B α ↦ by rw [cofibration_iff, hC]; rfl,
    hW_iff, fun A B α ↦ ?_, fun Z ↦ (hFib Z).trans (isLocal_iff_isBifibered hG₁ hG₂)⟩
  rw [fibration_iff, hF]
  constructor
  · intro h X Y β hCβ hWβ
    exact h β ⟨hCβ, (weakEquivalence_iff β).1 ((hW_iff β).2 hWβ) |> fun hw ↦ hW ▸ hw⟩
  · intro h X Y β ⟨hCβ, hWβ⟩
    exact h β hCβ ((hW_iff β).1 ((weakEquivalence_iff β).2 (hW.symm ▸ hWβ)))

end HigherAlgebra.BiCartesian.DoublyMarkedOver
