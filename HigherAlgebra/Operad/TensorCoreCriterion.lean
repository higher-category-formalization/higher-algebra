module

public import HigherAlgebra.Operad.Bifunctor
public import HigherAlgebra.Operad.InertCones
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import Mathlib.CategoryTheory.Products.Basic
import HigherAlgebra.Operad.FiberwiseInertEdges
import HigherAlgebra.Operad.PreoperadSmashCharacterization
import HigherAlgebra.Quasicategory.MapsOverRestrictionTests
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Core criterion and uniqueness for tensor products of ∞-operads

Let `smash : N(Fin∗) × N(Fin∗) ⟶ N(Fin∗)` be a map preserving pairs of inert edges (for instance,
the nerve of a bifunctor `F : Fin∗ × Fin∗ ⥤ Fin∗` preserving pairs of inert morphisms), and let
`p : P ⟶ N(Fin∗)` and `q : Q ⟶ N(Fin∗)` be maps to the nerve of finite pointed sets.

* For any quasicategory `C` (in particular, `BiFunc(P, Q; R)` for an ∞-operad `R`), the
  equivalence core `equivalenceCore C` is the greatest Kan subcomplex of `C`
  (`isGreatest_kanComplex_equivalenceCore`).
* A bifunctor `f : P ⊗ Q ⟶ R` exhibits `R` as a tensor product of `P` and `Q` if and only if
  precomposition with `f` induces a simplicial homotopy equivalence on equivalence cores
  `Alg_R(X)^≃ ⟶ BiFunc(P, Q; X)^≃` for every ∞-operad `X`
  (`exhibitsOperadTensorProduct_iff_hasSimplicialHomotopyInverse_equivalenceCoreMap`).
  The converse reduces via `categoricalEquivalences_iff_mapsOverRestrictionCoreTests` to testing
  the core criterion on the cotensor ∞-operads `fiberwiseDiagrams K s`, which are ∞-operads by
  `IsInfinityOperad.fiberwiseDiagrams_proj`.
* Any two tensor products of `P` and `Q` are equivalent via mutually inverse maps of ∞-operads
  whose composites are joined to the identities by edges in the equivalence cores of the algebra
  categories (`exists_operadEquiv_of_exhibitsOperadTensorProduct`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
open MonoidalClosed Opposite SSet
open HigherToposTheory (fullSubcategory nerveEdge nerveProdComparison overMappingSpace
  overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
  kanComplex_equivalenceCore)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

/-- The equivalence core of a quasicategory is its greatest Kan subcomplex. -/
theorem isGreatest_kanComplex_equivalenceCore (C : SSet.{u}) [C.Quasicategory] :
    IsGreatest (Set.ofPred fun A : C.Subcomplex ↦ (A : SSet.{u}).KanComplex)
      (equivalenceCore C) := by
  refine ⟨kanComplex_equivalenceCore C, fun A hA ↦ ?_⟩
  have : (A : SSet.{u}).KanComplex := hA
  let g := (equivalenceCoreLiftEquiv A C).symm A.ι
  have hg : g ≫ (equivalenceCore C).ι = A.ι := (equivalenceCoreLiftEquiv A C).apply_symm_apply A.ι
  intro n s hs
  have h : (equivalenceCore C).ι.app n (g.app n ⟨s, hs⟩) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg n) ⟨s, hs⟩
  exact h ▸ (g.app n ⟨s, hs⟩).2

variable {P Q : SSet.{u}}

private theorem lift_comp_tensorHom_comp_smash_mem_inertEdges
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    (hsmash : ∀ {α β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}},
      α ∈ inertEdges.{u} → β ∈ inertEdges.{u} → lift α β ≫ smash ∈ inertEdges.{u})
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {α : (Δ[1] : SSet.{u}) ⟶ P} {β : (Δ[1] : SSet.{u}) ⟶ Q}
    (hα : IsInertEdge p α) (hβ : IsInertEdge q β) :
    lift α β ≫ (p ⊗ₘ q) ≫ smash ∈ inertEdges.{u} := by
  have h : lift α β ≫ (p ⊗ₘ q) = lift (α ≫ p) (β ≫ q) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h]
  exact hsmash hα.1 hβ.1

private theorem lift_comp_nerveProdComparison_comp_nerveMap_mem_inertEdges
    {F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u}}
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {α β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (hα : α ∈ inertEdges.{u}) (hβ : β ∈ inertEdges.{u}) :
    lift α β ≫ nerveProdComparison _ _ ≫ nerveMap F ∈ inertEdges.{u} := by
  obtain ⟨M, M', f₁, rfl, fi⟩ := hα
  obtain ⟨N, N', g₁, rfl, gi⟩ := hβ
  refine ⟨_, _, _, ?_, hF f₁ g₁ fi gi⟩
  rw [← Category.assoc, ← HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, HigherToposTheory.nerveProdComparison_app]
  exact ComposableArrows.ext₁ rfl rfl (by
    change CategoryTheory.Prod.mkHom f₁ g₁ = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f₁ g₁ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

private theorem mapsOverSubcomplex_congr {A X S : SSet.{u}} {a : A ⟶ S} {p : X ⟶ S}
    {Q Q' : (A ⟶ X) → Prop} (h : ∀ G, G ≫ p = a → (Q G ↔ Q' G)) :
    mapsOverSubcomplex a p Q = mapsOverSubcomplex a p Q' :=
  congrArg (fullSubcategory _) (funext fun G ↦ propext
    (h _ (Over.w (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p)
      (HomotopyCategory.objEquiv G)))))

private theorem eqToIso_toSSet_comp_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    (eqToIso (congrArg SSet.Subcomplex.toSSet h)).hom ≫ B.ι = A.ι := by
  subst h
  exact Category.id_comp _

private theorem hasSimplicialHomotopyInverse_equivalenceCoreMap_congr {A A' B B' : SSet.{u}}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'}
    (hfg : (eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom = g)
    (hf : HasSimplicialHomotopyInverse (equivalenceCoreMap f)) :
    HasSimplicialHomotopyInverse (equivalenceCoreMap g) := by
  subst hA; subst hB
  simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] at hfg
  exact hfg ▸ hf

private theorem exists_mapsOverSubcomplex_precomp_congr {A B X S : SSet.{u}} {a : A ⟶ S}
    {b : B ⟶ S} {p : X ⟶ S} {k : A ⟶ B} {P P' : (A ⟶ X) → Prop} {Q Q' : (B ⟶ X) → Prop}
    (hP : mapsOverSubcomplex a p P = mapsOverSubcomplex a p P')
    (hQ : mapsOverSubcomplex b p Q = mapsOverSubcomplex b p Q')
    (h : ∃ θ : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p P : SSet.{u}),
      θ ≫ mapsOverInclusion a p P = mapsOverInclusion b p Q ≫ (pre k).app X ∧
      HasSimplicialHomotopyInverse (equivalenceCoreMap θ)) :
    ∃ ψ : (mapsOverSubcomplex b p Q' : SSet.{u}) ⟶ (mapsOverSubcomplex a p P' : SSet.{u}),
      ψ ≫ mapsOverInclusion a p P' = mapsOverInclusion b p Q' ≫ (pre k).app X ∧
      HasSimplicialHomotopyInverse (equivalenceCoreMap ψ) := by
  obtain ⟨θ, hθ, hinv⟩ := h
  let eP := eqToIso (congrArg SSet.Subcomplex.toSSet hP)
  let eQ := eqToIso (congrArg SSet.Subcomplex.toSSet hQ)
  have heP : eP.hom ≫ mapsOverInclusion a p P' = mapsOverInclusion a p P := by
    rw [mapsOverInclusion, mapsOverInclusion, ← Category.assoc, eqToIso_toSSet_comp_ι hP]
  have heQ : eQ.inv ≫ mapsOverInclusion b p Q = mapsOverInclusion b p Q' := by
    rw [mapsOverInclusion, mapsOverInclusion, ← Category.assoc]
    exact congrArg (· ≫ _) (eqToIso_toSSet_comp_ι hQ.symm)
  refine ⟨eQ.inv ≫ θ ≫ eP.hom, ?_,
    hasSimplicialHomotopyInverse_equivalenceCoreMap_congr
      (congrArg SSet.Subcomplex.toSSet hQ) (congrArg SSet.Subcomplex.toSSet hP) rfl hinv⟩
  rw [Category.assoc, Category.assoc, heP, hθ, reassoc_of% heQ]

/-- **Core criterion for tensor products of ∞-operads.** A bifunctor `f : P ⊗ Q ⟶ R` exhibits `R`
as a tensor product of `P` and `Q` if and only if for every ∞-operad `X`, precomposition with `f`
induces a simplicial homotopy equivalence on equivalence cores. -/
theorem exhibitsOperadTensorProduct_iff_hasSimplicialHomotopyInverse_equivalenceCoreMap
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    (hsmash : ∀ {α β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}},
      α ∈ inertEdges.{u} → β ∈ inertEdges.{u} → lift α β ≫ smash ∈ inertEdges.{u})
    {R : SSet.{u}} {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {r : R ⟶ FinitePointed.nerve.{u}} {f : P ⊗ Q ⟶ R} (hf : IsOperadBifunctor smash p q r f) :
    ExhibitsOperadTensorProduct smash p q r f ↔
      ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
        IsInfinityOperad s →
        ∃ θ : (algebraSubcomplex r s : SSet.{u}) ⟶ (bifunctorSubcomplex smash p q s : SSet.{u}),
          θ ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) =
            mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X ∧
          HasSimplicialHomotopyInverse (equivalenceCoreMap θ) := by
  constructor
  · intro h X _ s hs
    obtain ⟨θ, hθ, hcat⟩ := h X s hs
    exact ⟨θ, hθ, hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hcat⟩
  · intro hcore X _ s hs
    have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
    obtain ⟨θ, hθ, -⟩ := hcore X s hs
    refine ⟨θ, hθ, (categoricalEquivalences_iff_mapsOverRestrictionCoreTests hf.1 hθ).2 fun K ↦ ?_⟩
    obtain ⟨hqK, hsK⟩ := hs.fiberwiseDiagrams_proj K
    have : (fiberwiseDiagrams K s).Quasicategory := hqK
    let d := fiberwiseDiagrams.proj K s
    have hV : mapsOverSubcomplex r d (IsOperadMap r d) =
        mapsOverSubcomplex r d (mapsOverPointwise K s (IsOperadMap r s)) :=
      mapsOverSubcomplex_congr fun G hG ↦
        inertMaps_fiberwiseDiagrams_iff hs.1 (fun _ he ↦ he.1) hG
    have hU : mapsOverSubcomplex ((p ⊗ₘ q) ≫ smash) d (IsOperadBifunctor smash p q d) =
        mapsOverSubcomplex ((p ⊗ₘ q) ≫ smash) d
          (mapsOverPointwise K s (IsOperadBifunctor smash p q s)) :=
      mapsOverSubcomplex_congr fun G hG ↦ by
        constructor
        · intro hG' k
          refine ⟨by rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp, hG],
            fun α β hα hβ ↦ ?_⟩
          rw [← Category.assoc]
          exact ((isInertEdge_fiberwiseDiagrams_iff hs.1 _).1 (hG'.2 α β hα hβ)).2 k
        · intro hG'
          refine ⟨hG, fun α β hα hβ ↦ (isInertEdge_fiberwiseDiagrams_iff hs.1 _).2 ⟨?_, fun k ↦ ?_⟩⟩
          · rw [Category.assoc, hG]
            exact lift_comp_tensorHom_comp_smash_mem_inertEdges hsmash hα hβ
          · rw [Category.assoc]
            exact (hG' k).2 α β hα hβ
    exact exists_mapsOverSubcomplex_precomp_congr hU hV (hcore (fiberwiseDiagrams K s) d hsK)

private theorem overSubcomplex_vertex_ext {A X S : SSet.{u}} {a : A ⟶ S} {p : X ⟶ S}
    {U : (overMappingSpace (Over.mk a) (Over.mk p)).Subcomplex} {x y : (U : SSet.{u}) _⦋0⦌}
    (h : (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) x.1).left =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) y.1).left) : x = y :=
  Subtype.ext ((overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p)).injective
    (Over.OverMorphism.ext h))

private theorem precomp_app_vertex {A B X S : SSet.{u}} {a : A ⟶ S} {b : B ⟶ S} {p : X ⟶ S}
    {k : A ⟶ B} {P : (A ⟶ X) → Prop} {Q : (B ⟶ X) → Prop}
    {θ : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p P : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion a p P = mapsOverInclusion b p Q ≫ (pre k).app X)
    (x : (mapsOverSubcomplex b p Q : SSet.{u}) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) (θ.app (op ⦋0⦌) x).1).left =
      k ≫ (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) x.1).left := by
  rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, hθ, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← (functionSpaceVertexEquiv B X).apply_symm_apply
      ((mapsOverInclusion b p Q).app (op ⦋0⦌) x),
    functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply,
    functionSpaceVertexEquiv_symm_mapsOverInclusion]

private theorem postcomp_app_vertex {A X Y S : SSet.{u}} {a : A ⟶ S} {p : X ⟶ S} {q : Y ⟶ S}
    {b : X ⟶ Y} {P : (A ⟶ X) → Prop} {Q : (A ⟶ Y) → Prop}
    {π : (mapsOverSubcomplex a p P : SSet.{u}) ⟶ (mapsOverSubcomplex a q Q : SSet.{u})}
    (hπ : π ≫ mapsOverInclusion a q Q = mapsOverInclusion a p P ≫ (ihom A).map b)
    (x : (mapsOverSubcomplex a p P : SSet.{u}) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) (π.app (op ⦋0⦌) x).1).left =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) x.1).left ≫ b := by
  rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, hπ, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← (functionSpaceVertexEquiv A X).apply_symm_apply
      ((mapsOverInclusion a p P).app (op ⦋0⦌) x),
    functionSpaceVertexEquiv_post, Equiv.symm_apply_apply,
    functionSpaceVertexEquiv_symm_mapsOverInclusion]

private theorem exists_edge_equivalenceCore_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ a b : (equivalenceCore C : SSet.{u}) _⦋0⦌,
      a.1 = x ∧ b.1 = y ∧ Nonempty (Edge a b) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hinv : Nonempty e.InvStruct :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).1 (he ▸ i.isIso_hom)
  have heCore : e.edge ∈ (equivalenceCore C).obj (op ⦋1⦌) :=
    edge_mem_equivalenceCore_iff.2 (hinv.map fun I ↦ I.ofEq rfl)
  let e' : (equivalenceCore C : SSet.{u}) _⦋1⦌ := ⟨e.edge, heCore⟩
  have hx : x ∈ (equivalenceCore C).obj (op ⦋0⦌) := by
    have h : C.δ 1 e.edge = x := e.src_eq
    rw [← h]
    exact (equivalenceCore C).map (SimplexCategory.δ 1).op heCore
  have hy : y ∈ (equivalenceCore C).obj (op ⦋0⦌) := by
    have h : C.δ 0 e.edge = y := e.tgt_eq
    rw [← h]
    exact (equivalenceCore C).map (SimplexCategory.δ 0).op heCore
  let a : (equivalenceCore C : SSet.{u}) _⦋0⦌ := ⟨x, hx⟩
  let b : (equivalenceCore C : SSet.{u}) _⦋0⦌ := ⟨y, hy⟩
  exact ⟨a, b, rfl, rfl, ⟨Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩⟩

private theorem exists_equivalentToId_of_bifunctor_isos
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {R S : SSet.{u}} [R.Quasicategory] [S.Quasicategory]
    {r : R ⟶ FinitePointed.nerve.{u}} {s : S ⟶ FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r)
    {f : P ⊗ Q ⟶ R} (hRf : ExhibitsOperadTensorProduct smash p q r f)
    {g : P ⊗ Q ⟶ S}
    {a : R ⟶ S} (ha : IsOperadMap r s a) {b : S ⟶ R} (hb : IsOperadMap s r b)
    {vfa vg : (bifunctorSubcomplex smash p q s : SSet.{u}) _⦋0⦌}
    (hvfa : (overMappingSpaceVertexEquiv _ _ vfa.1).left = f ≫ a)
    (hvg : (overMappingSpaceVertexEquiv _ _ vg.1).left = g)
    (ia : HomotopyCategory.mk vfa ≅ HomotopyCategory.mk vg)
    {vgb vf : (bifunctorSubcomplex smash p q r : SSet.{u}) _⦋0⦌}
    (hvgb : (overMappingSpaceVertexEquiv _ _ vgb.1).left = g ≫ b)
    (hvf : (overMappingSpaceVertexEquiv _ _ vf.1).left = f)
    (ib : HomotopyCategory.mk vgb ≅ HomotopyCategory.mk vf) :
    ∃ u v : (equivalenceCore (algebraSubcomplex r r) : SSet.{u}) _⦋0⦌,
      (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) u.1.1).left = a ≫ b ∧
      (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) v.1.1).left = 𝟙 R ∧
      Nonempty (Edge u v) := by
  obtain ⟨θ, hθ, hθcat⟩ := hRf R r hr
  have : (SSet.mapHomotopyCategory θ).IsEquivalence :=
    ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
      θ).2 hθcat).isEquivalence_mapHomotopyCategory
  obtain ⟨π, hπ⟩ : ∃ π : (bifunctorSubcomplex smash p q s : SSet.{u}) ⟶
      (bifunctorSubcomplex smash p q r : SSet.{u}),
      π ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) r (IsOperadBifunctor smash p q r) =
        mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) ≫
          (ihom (P ⊗ Q)).map b := by
    obtain rfl : b ≫ r = s := hb.1
    exact exists_comp_mapsOverInclusion_eq_comp_map b r ((p ⊗ₘ q) ≫ smash) fun _ hG ↦ hG.comp hb
  obtain ⟨(vab : (algebraSubcomplex r r : SSet.{u}) _⦋0⦌), -, hvab⟩ :=
    exists_mapsOverInclusion_app_eq (a := r) (p := r) (Q := IsOperadMap r r)
      (a ≫ b) (ha.comp hb).1 (ha.comp hb)
  obtain ⟨(vid : (algebraSubcomplex r r : SSet.{u}) _⦋0⦌), -, hvid⟩ :=
    exists_mapsOverInclusion_app_eq (a := r) (p := r) (Q := IsOperadMap r r)
      (𝟙 R) (Category.id_comp r) (IsOperadMap.id r)
  have h1 : θ.app (op ⦋0⦌) vab = π.app (op ⦋0⦌) vfa :=
    overSubcomplex_vertex_ext <| (precomp_app_vertex hθ vab).trans <| by
      rw [hvab, ← Category.assoc, ← hvfa]
      exact (postcomp_app_vertex hπ vfa).symm
  have h2 : π.app (op ⦋0⦌) vg = vgb :=
    overSubcomplex_vertex_ext <| (postcomp_app_vertex hπ vg).trans (by rw [hvg, hvgb])
  have h3 : θ.app (op ⦋0⦌) vid = vf :=
    overSubcomplex_vertex_ext <| (precomp_app_vertex hθ vid).trans
      (by rw [hvid, Category.comp_id, hvf])
  have isoB : (SSet.mapHomotopyCategory θ).obj (HomotopyCategory.mk vab) ≅
      (SSet.mapHomotopyCategory θ).obj (HomotopyCategory.mk vid) :=
    eqToIso (congrArg HomotopyCategory.mk h1) ≪≫
      (SSet.mapHomotopyCategory π).mapIso ia ≪≫
      eqToIso (congrArg HomotopyCategory.mk h2) ≪≫ ib ≪≫
      eqToIso (congrArg HomotopyCategory.mk h3.symm)
  have isoA : HomotopyCategory.mk vab ≅ HomotopyCategory.mk vid :=
    (SSet.mapHomotopyCategory θ).preimageIso isoB
  obtain ⟨u, v, hu, hv, he⟩ := exists_edge_equivalenceCore_of_iso isoA
  exact ⟨u, v, by rw [hu, hvab], by rw [hv, hvid], he⟩

/-- **Uniqueness of tensor products of ∞-operads.** Any two ∞-operads exhibited as tensor products
of `P` and `Q` over `smash` admit mutually inverse maps of ∞-operads whose composites are joined to
the identities by edges in the equivalence cores of the algebra categories. -/
theorem exists_operadEquiv_of_exhibitsOperadTensorProduct
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {R S : SSet.{u}} [R.Quasicategory] [S.Quasicategory]
    {r : R ⟶ FinitePointed.nerve.{u}} {s : S ⟶ FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    {f : P ⊗ Q ⟶ R} (hf : IsOperadBifunctor smash p q r f)
    (hRf : ExhibitsOperadTensorProduct smash p q r f)
    {g : P ⊗ Q ⟶ S} (hg : IsOperadBifunctor smash p q s g)
    (hSg : ExhibitsOperadTensorProduct smash p q s g) :
    ∃ (a : R ⟶ S) (b : S ⟶ R), IsOperadMap r s a ∧ IsOperadMap s r b ∧
      (∃ u v : (equivalenceCore (algebraSubcomplex r r) : SSet.{u}) _⦋0⦌,
        (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) u.1.1).left = a ≫ b ∧
        (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) v.1.1).left = 𝟙 R ∧
        Nonempty (Edge u v)) ∧
      (∃ u v : (equivalenceCore (algebraSubcomplex s s) : SSet.{u}) _⦋0⦌,
        (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk s) u.1.1).left = b ≫ a ∧
        (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk s) v.1.1).left = 𝟙 S ∧
        Nonempty (Edge u v)) := by
  obtain ⟨(vf : (bifunctorSubcomplex smash p q r : SSet.{u}) _⦋0⦌), -, hvf⟩ :=
    exists_mapsOverInclusion_app_eq (a := (p ⊗ₘ q) ≫ smash) (p := r)
      (Q := IsOperadBifunctor smash p q r) f hf.1 hf
  obtain ⟨(vg : (bifunctorSubcomplex smash p q s : SSet.{u}) _⦋0⦌), -, hvg⟩ :=
    exists_mapsOverInclusion_app_eq (a := (p ⊗ₘ q) ≫ smash) (p := s)
      (Q := IsOperadBifunctor smash p q s) g hg.1 hg
  obtain ⟨θRS, hθRS, hθRScat⟩ := hRf S s hs
  have : (SSet.mapHomotopyCategory θRS).IsEquivalence :=
    ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
      θRS).2 hθRScat).isEquivalence_mapHomotopyCategory
  let va : (algebraSubcomplex r s : SSet.{u}) _⦋0⦌ :=
    HomotopyCategory.objEquiv ((SSet.mapHomotopyCategory θRS).objPreimage (HomotopyCategory.mk vg))
  have ia : HomotopyCategory.mk (θRS.app (op ⦋0⦌) va) ≅ HomotopyCategory.mk vg :=
    (SSet.mapHomotopyCategory θRS).objObjPreimageIso (HomotopyCategory.mk vg)
  let a : R ⟶ S := (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk s) va.1).left
  have ha : IsOperadMap r s a := (HigherToposTheory.mem_fullSubcategory_obj_zero _ va.1).1 va.2
  have hvfa : (overMappingSpaceVertexEquiv _ _ (θRS.app (op ⦋0⦌) va).1).left = f ≫ a :=
    precomp_app_vertex hθRS va
  obtain ⟨θSR, hθSR, hθSRcat⟩ := hSg R r hr
  have : (SSet.mapHomotopyCategory θSR).IsEquivalence :=
    ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
      θSR).2 hθSRcat).isEquivalence_mapHomotopyCategory
  let vb : (algebraSubcomplex s r : SSet.{u}) _⦋0⦌ :=
    HomotopyCategory.objEquiv ((SSet.mapHomotopyCategory θSR).objPreimage (HomotopyCategory.mk vf))
  have ib : HomotopyCategory.mk (θSR.app (op ⦋0⦌) vb) ≅ HomotopyCategory.mk vf :=
    (SSet.mapHomotopyCategory θSR).objObjPreimageIso (HomotopyCategory.mk vf)
  let b : S ⟶ R := (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk r) vb.1).left
  have hb : IsOperadMap s r b := (HigherToposTheory.mem_fullSubcategory_obj_zero _ vb.1).1 vb.2
  have hvgb : (overMappingSpaceVertexEquiv _ _ (θSR.app (op ⦋0⦌) vb).1).left = g ≫ b :=
    precomp_app_vertex hθSR vb
  exact ⟨a, b, ha, hb,
    exists_equivalentToId_of_bifunctor_isos hr hRf ha hb hvfa hvg ia hvgb hvf ib,
    exists_equivalentToId_of_bifunctor_isos hs hSg hb ha hvgb hvf ib hvfa hvg ia⟩

/-- **Higher Algebra, Remark 2.2.5.4 (general form).** For any bifunctor `F : Fin∗ × Fin∗ ⥤ Fin∗`
preserving pairs of inert morphisms, the space of bifunctors is the greatest Kan subcomplex of
`BiFunc`, a bifunctor exhibits a tensor product iff precomposition is a homotopy equivalence on
cores for all target ∞-operads, and tensor products are unique up to equivalence of ∞-operads. -/
theorem operadTensorProductCoreCriterion
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    (P Q R : SSet.{u}) [R.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (r : R ⟶ FinitePointed.nerve.{u}) (hr : IsInfinityOperad r) :
    let smash := nerveProdComparison _ _ ≫ nerveMap F
    IsGreatest (Set.ofPred fun A : (bifunctorSubcomplex smash p q r : SSet.{u}).Subcomplex ↦
      (A : SSet.{u}).KanComplex)
      (equivalenceCore (bifunctorSubcomplex smash p q r)) ∧
    ∀ f : P ⊗ Q ⟶ R, IsOperadBifunctor smash p q r f →
      (ExhibitsOperadTensorProduct smash p q r f ↔
        ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
          IsInfinityOperad s →
          ∃ θ : (algebraSubcomplex r s : SSet.{u}) ⟶ (bifunctorSubcomplex smash p q s : SSet.{u}),
            θ ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) =
              mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X ∧
            HasSimplicialHomotopyInverse (equivalenceCoreMap θ)) ∧
      (ExhibitsOperadTensorProduct smash p q r f →
        ∀ (S : SSet.{u}) [S.Quasicategory] (s : S ⟶ FinitePointed.nerve.{u}),
          IsInfinityOperad s → ∀ g : P ⊗ Q ⟶ S, IsOperadBifunctor smash p q s g →
          ExhibitsOperadTensorProduct smash p q s g →
          ∃ (a : R ⟶ S) (b : S ⟶ R), IsOperadMap r s a ∧ IsOperadMap s r b ∧
            (∃ u v : (equivalenceCore (algebraSubcomplex r r) : SSet.{u}) _⦋0⦌,
              (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) u.1.1).left = a ≫ b ∧
              (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk r) v.1.1).left = 𝟙 R ∧
              Nonempty (Edge u v)) ∧
            (∃ u v : (equivalenceCore (algebraSubcomplex s s) : SSet.{u}) _⦋0⦌,
              (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk s) u.1.1).left = b ≫ a ∧
              (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk s) v.1.1).left = 𝟙 S ∧
              Nonempty (Edge u v))) :=
  ⟨isGreatest_kanComplex_equivalenceCore _, fun _ hf ↦
    ⟨exhibitsOperadTensorProduct_iff_hasSimplicialHomotopyInverse_equivalenceCoreMap
        (lift_comp_nerveProdComparison_comp_nerveMap_mem_inertEdges hF) hf,
      fun hRf _ _ _ hs _ hg hSg ↦
        exists_operadEquiv_of_exhibitsOperadTensorProduct hr hs hf hRf hg hSg⟩⟩

end HigherAlgebra.Operad
