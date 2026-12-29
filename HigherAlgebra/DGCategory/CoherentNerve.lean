module

public import HigherAlgebra.DGCategory.Nerve.CubeFamily
public import HigherAlgebra.DGCategory.SimplicialCategory
public import HigherAlgebra.DGCategory.Nerve.ThickeningChains

/-!
# The homotopy coherent nerve of a simplicial model of a differential graded category

Let `D` be a differential graded category. A `SimplicialModel` of `D` is a simplicial category with
the same objects whose mapping spaces are the simplicial sets of normalized families of chains in
the complexes of morphisms of `D`, with the Alexander–Whitney product as composition. The simplicial
category that the Dold–Kan correspondence gives for the truncated complexes of morphisms is a model,
see `SimplicialModel.ofGamma`.

A simplex of the homotopy coherent nerve is a simplicial functor `F` from the simplicial thickening
of `Fin (n + 1)`. The chains of its values form the family `SimplicialModel.cubeFamily F`. We prove
that simplicial functors correspond to the families with the property `CubeFamily.IsFunctorial`:
`exists_cubeFamily_eq` constructs the functor of a family, and `cubeFamily_ext` says that a functor
is determined by its family.
-/

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open AlgebraicTopology.DoldKan CategoryTheory.SimplicialObject
open HigherToposTheory.ChainComplexMappingComposition
open HigherAlgebra.Homology HigherAlgebra.DoldKan HigherAlgebra.SimplicialCategory
open HigherAlgebra.DGNerve
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w}

/-- A simplicial category with objects `C` whose mapping spaces are identified with the normalized
families of chains in the complexes `D.Map X Y`. The identities and the composition are those of
`D.simplicialCategory`. -/
structure SimplicialModel (D : DGCategory.{w, v} k C) [EnrichedCategory SSet.{v} C] where
  /-- The mapping spaces are simplicial sets of normalized families. -/
  iso (X Y : C) : (X ⟶[SSet.{v}] Y) ≅ normalizedFamilies (D.Map X Y)
  /-- The identities are the points of the cycles `D.one X`. -/
  iso_id (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌) :
    ((iso X X).hom.app (op ⦋n⦌) ((eId SSet.{v} X).app (op ⦋n⦌) z)).1 =
      SimplexFamily.unit n (D.one X)
  /-- The composition is the Alexander–Whitney product. -/
  iso_comp (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌) :
    ((iso X Z).hom.app (op ⦋n⦌) ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g))).1 =
      SimplexFamily.prod (D.compPairing X Y Z) ((iso Y Z).hom.app (op ⦋n⦌) g).1
        ((iso X Y).hom.app (op ⦋n⦌) f).1

namespace SimplicialModel

variable {D : DGCategory.{w, v} k C} [EnrichedCategory SSet.{v} C]

section Gamma

variable {T : C → C → ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (D.Map X Y).X (n : ℤ)}
  (hi : ∀ X Y, IsTruncation (D.Map X Y) (T X Y) (i X Y))
  (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
    ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y)))

variable (i) in
/-- The chain of a simplex, for mapping spaces given by the Dold–Kan construction. -/
noncomputable def gammaChain {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) :
    (D.Map X Y).X (n : ℤ) :=
  i X Y n ((Γ₀.splitting (T X Y)).πSummand (Splitting.IndexSet.id (op ⦋n⦌))
    ((θ X Y).hom.app (op ⦋n⦌) s))

private theorem gammaEquiv_app {X Y : C} {n m : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (gammaEquiv (hi X Y) n ((θ X Y).hom.app (op ⦋n⦌) s)).1 m α =
      gammaChain i θ ((X ⟶[SSet.{v}] Y).map α.op s) :=
  (gammaEquiv_apply (hi X Y) n _ m α).trans (congrArg (fun t => i X Y m
    ((Γ₀.splitting (T X Y)).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) t))
    (ConcreteCategory.congr_hom ((θ X Y).hom.naturality α.op) s).symm)

/-- Let the mapping spaces be given by the Dold–Kan construction of the truncations of `D.Map X Y`.
If the chains of the identities and of composites are given by the unit and the Alexander–Whitney
formula, then this is a model. -/
noncomputable def ofGamma
    (h0 : ∀ (X : C) (z : (𝟙_ SSet.{v}) _⦋0⦌),
      gammaChain i θ ((eId SSet.{v} X).app (op ⦋0⦌) z) = D.one X)
    (h1 : ∀ (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n + 1⦌),
      gammaChain i θ ((eId SSet.{v} X).app (op ⦋n + 1⦌) z) = 0)
    (h2 : ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
      gammaChain i θ ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
        ∑ p : Fin (n + 1), D.comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
          (gammaChain i θ ((Y ⟶[SSet.{v}] Z).map (SimplexCategory.subinterval 0 p (by lia)).op g))
          (gammaChain i θ ((X ⟶[SSet.{v}] Y).map
            (SimplexCategory.subinterval p (n - p) (by lia)).op f))) :
    D.SimplicialModel where
  iso X Y := θ X Y ≪≫ gammaIso (hi X Y)
  iso_id X n z := by
    refine funext₂ fun m α => (gammaEquiv_app hi θ _ α).trans ?_
    have h := ConcreteCategory.congr_hom ((eId SSet.{v} X).naturality α.op) z
    refine (congrArg (gammaChain i θ) h).symm.trans ?_
    cases m with
    | zero => exact h0 X _
    | succ m => exact h1 X m _
  iso_comp X Y Z n f g := by
    refine funext₂ fun m α => (gammaEquiv_app hi θ _ α).trans ?_
    let z : ((X ⟶[SSet.{v}] Y) ⊗ (Y ⟶[SSet.{v}] Z)) _⦋n⦌ := (f, g)
    have h := ConcreteCategory.congr_hom ((eComp SSet.{v} X Y Z).naturality α.op) z
    refine (congrArg (gammaChain i θ) h).symm.trans ((h2 X Y Z m _ _).trans ?_)
    have hm {X Y : C} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) {l : ℕ} {β γ : ⦋l⦌ ⟶ ⦋m⦌} (hβ : β = γ) :
        gammaChain i θ ((X ⟶[SSet.{v}] Y).map β.op ((X ⟶[SSet.{v}] Y).map α.op s)) =
          (gammaEquiv (hi X Y) n ((θ X Y).hom.app (op ⦋n⦌) s)).1 l (γ ≫ α) := by
      subst hβ
      refine Eq.trans ?_ (gammaEquiv_app hi θ s (β ≫ α)).symm
      exact congrArg (gammaChain i θ)
        (ConcreteCategory.congr_hom ((X ⟶[SSet.{v}] Y).map_comp α.op β.op) s).symm
    refine sum_congr rfl fun p _ => congrArg₂ (fun s t => D.comp _ s t) (hm g ?_) (hm f ?_)
    all_goals ext j : 3; exact Fin.ext (Nat.add_comm _ _)

end Gamma

variable (S : D.SimplicialModel)

/-- The chain of a simplex of a mapping space. -/
def chain {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) : (D.Map X Y).X (n : ℤ) :=
  ((S.iso X Y).hom.app (op ⦋n⦌) s).1 n (𝟙 _)

/-- The chains for the model of the Dold–Kan construction. -/
theorem chain_ofGamma {T : C → C → ChainComplex AddCommGrpCat.{v} ℕ}
    {i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (D.Map X Y).X (n : ℤ)}
    (hi : ∀ X Y, IsTruncation (D.Map X Y) (T X Y) (i X Y))
    (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y)))
    (h0 h1 h2) {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) :
    (ofGamma hi θ h0 h1 h2).chain s = gammaChain i θ s :=
  gammaEquiv_apply_id (hi X Y) n _

/-- The values of the family of a simplex are the chains of its restrictions. -/
theorem iso_app_apply {X Y : C} {n m : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((S.iso X Y).hom.app (op ⦋n⦌) s).1 m α = S.chain ((X ⟶[SSet.{v}] Y).map α.op s) := by
  refine Eq.trans ?_ (congrArg (fun c : (normalizedFamilies (D.Map X Y)) _⦋m⦌ => c.1 m (𝟙 _))
    (ConcreteCategory.congr_hom ((S.iso X Y).hom.naturality α.op) s)).symm
  exact congrArg (((S.iso X Y).hom.app (op ⦋n⦌) s).1 m) (Category.id_comp α).symm

/-- Maps to a mapping space are determined by the chains of their values. -/
theorem hom_ext_chain {X Y : C} {K : SSet.{v}} {f g : K ⟶ (X ⟶[SSet.{v}] Y)}
    (h : ∀ (n : ℕ) (x : K _⦋n⦌), S.chain (f.app (op ⦋n⦌) x) = S.chain (g.app (op ⦋n⦌) x)) :
    f = g := by
  rw [← cancel_mono (S.iso X Y).hom]
  refine normalizedFamilies_hom_ext fun n x => funext₂ fun m α => ?_
  refine (S.iso_app_apply _ α).trans (Eq.trans ?_ (S.iso_app_apply _ α).symm)
  have h1 := ConcreteCategory.congr_hom (f.naturality α.op) x
  have h2 := ConcreteCategory.congr_hom (g.naturality α.op) x
  exact ((congrArg S.chain h1).symm.trans (h m _)).trans (congrArg S.chain h2)

/-- The chains of the identities. -/
theorem chain_id (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌) :
    S.chain ((eId SSet.{v} X).app (op ⦋n⦌) z) =
      SimplexFamily.unit (M := D.Map X X) n (D.one X) n (𝟙 _) :=
  congrFun₂ (S.iso_id X n z) n (𝟙 _)

/-- The chain of a composite. -/
theorem chain_comp {X Y Z : C} {n : ℕ} (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌) :
    S.chain ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
      ∑ p : Fin (n + 1), D.compose n (S.chain ((Y ⟶[SSet.{v}] Z).map (front p).op g))
        (S.chain ((X ⟶[SSet.{v}] Y).map (back p).op f)) := by
  refine (congrFun₂ (S.iso_comp X Y Z n f g) n (𝟙 _)).trans (sum_congr rfl fun p _ => ?_)
  rw [compose_of (by lia), Category.comp_id, Category.comp_id, iso_app_apply, iso_app_apply]
  rfl

section CubeFamily

variable {n : ℕ}

/-- The chains of the values of a simplicial functor on the simplicial thickening of `Fin (n + 1)`,
indexed by chains of subsets. The value is zero for sequences of subsets that do not belong to a
simplex. -/
noncomputable def cubeFamily
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    CubeFamily D fun j => F.obj (vertex j) := fun a b m =>
  Function.extend vertexSets (fun t => S.chain ((F.map (vertex a) (vertex b)).app (op ⦋m⦌) t)) 0

variable (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
  {a b i : Fin (n + 1)} {m : ℕ}

/-- The value of `cubeFamily` at the chain of subsets of a simplex. -/
theorem cubeFamily_vertexSets (t : (ThickeningHom.{v} a b) _⦋m⦌) :
    S.cubeFamily F a b m (vertexSets t) =
      S.chain ((F.map (vertex a) (vertex b)).app (op ⦋m⦌) t) :=
  vertexSets_injective.extend_apply _ _ t

private theorem cubeFamily_eq_zero {x : Fin (m + 1) → Finset (Fin (n + 1))}
    (h : ¬ IsPathChain a b x) : S.cubeFamily F a b m x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => h (ht ▸ isPathChain_vertexSets t)

private theorem iso_map_app (t : (ThickeningHom.{v} a b) _⦋m⦌) {l : ℕ} (β : ⦋l⦌ ⟶ ⦋m⦌) :
    ((S.iso _ _).hom.app (op ⦋m⦌) ((F.map (vertex a) (vertex b)).app (op ⦋m⦌) t)).1 l β =
      S.cubeFamily F a b l (vertexSets t ∘ β.toOrderHom) := by
  rw [iso_app_apply, ← vertexSets_map, cubeFamily_vertexSets]
  exact congrArg S.chain
    (ConcreteCategory.congr_hom ((F.map (vertex a) (vertex b)).naturality β.op) t).symm

/-- The chains of a simplicial functor satisfy the conditions `CubeFamily.IsFunctorial`. -/
theorem isFunctorial_cubeFamily : (S.cubeFamily F).IsFunctorial where
  eq_zero := S.cubeFamily_eq_zero F
  eq_zero_of_not_injective {a b m x} h := by
    by_cases hx : IsPathChain a b x
    swap
    · exact S.cubeFamily_eq_zero F hx
    obtain ⟨t, rfl⟩ := exists_vertexSets_eq hx
    have ht : t ∈ (ThickeningHom.{v} a b).degenerate m := by
      by_contra h1
      exact h (injective_vertexSets_of_nonDegenerate h1)
    obtain ⟨l, hl, β, _, y, rfl⟩ := (SSet.mem_degenerate_iff _ _).1 ht
    rw [vertexSets_map, ← iso_map_app]
    refine ((S.iso _ _).hom.app _ _).2.eq_zero _ fun h1 => ?_
    have := Fintype.card_le_of_injective _ h1
    simp at this
    lia
  d_succ {a b m x} hx := by
    obtain ⟨t, rfl⟩ := exists_vertexSets_eq hx
    have h := ((S.iso _ _).hom.app (op ⦋m + 1⦌)
      ((F.map (vertex a) (vertex b)).app (op ⦋m + 1⦌) t)).2.d_succ (𝟙 _)
    simp only [iso_map_app] at h
    exact h
  d_zero {a b x} hx := by
    obtain ⟨t, rfl⟩ := exists_vertexSets_eq hx
    have h := ((S.iso _ _).hom.app (op ⦋0⦌)
      ((F.map (vertex a) (vertex b)).app (op ⦋0⦌) t)).2.d_zero (𝟙 _)
    rw [iso_map_app] at h
    exact h
  one a := by
    let z : (𝟙_ SSet.{v}) _⦋0⦌ := PUnit.unit
    rw [← vertexSets_id (a := a) z, cubeFamily_vertexSets]
    exact (congrArg S.chain (ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_id (vertex a)) (op ⦋0⦌)) z)).trans (S.chain_id _ 0 z)
  comp {a i b m x y} hx hy := by
    obtain ⟨s, rfl⟩ := exists_vertexSets_eq hx
    obtain ⟨t, rfl⟩ := exists_vertexSets_eq hy
    let z : (ThickeningHom.{v} a i ⊗ ThickeningHom.{v} i b) _⦋m⦌ := (s, t)
    rw [← vertexSets_comp, cubeFamily_vertexSets]
    refine (congrArg S.chain (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp (vertex a) (vertex i) (vertex b)) (op ⦋m⦌)) z)).trans ?_
    refine (S.chain_comp _ _).trans (sum_congr rfl fun p _ => ?_)
    rw [← iso_app_apply, ← iso_app_apply]
    exact congrArg₂ _ (S.iso_map_app F t _) (S.iso_map_app F s _)

variable {X : Fin (n + 1) → C} {c : CubeFamily D X} (hc : c.IsFunctorial)

private noncomputable def cubeMap (a b : Fin (n + 1)) :
    ThickeningHom.{v} a b ⟶ normalizedFamilies (D.Map (X a) (X b)) where
  app Δ := ↾fun t => ⟨fun m α => c a b m (vertexSets (m := Δ.unop.len) t ∘ α.toOrderHom), by
    have h {m : ℕ} (α : ⦋m⦌ ⟶ ⦋Δ.unop.len⦌) :
        IsPathChain a b (vertexSets (m := Δ.unop.len) t ∘ α.toOrderHom) :=
      isPathChain_vertexSets ((ThickeningHom.{v} a b).map α.op t)
    exact ⟨fun α h' => hc.eq_zero_of_not_injective fun h => h' h.of_comp,
      fun α => hc.d_succ (h α), fun α => hc.d_zero (h α)⟩⟩

private theorem chain_cubeMap (t : (ThickeningHom.{v} a b) _⦋m⦌) :
    S.chain ((cubeMap hc a b ≫ (S.iso _ _).inv).app (op ⦋m⦌) t) = c a b m (vertexSets t) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (S.iso (X a) (X b)).inv_hom_id (op ⦋m⦌))
    ((cubeMap hc a b).app (op ⦋m⦌) t)
  exact (congrArg (fun y : (normalizedFamilies (D.Map (X a) (X b))) _⦋m⦌ => y.1 m (𝟙 _)) h).trans
    rfl

private theorem chain_map_cubeMap (t : (ThickeningHom.{v} a b) _⦋m⦌) {l : ℕ} (β : ⦋l⦌ ⟶ ⦋m⦌) :
    S.chain ((X a ⟶[SSet.{v}] X b).map β.op
      ((cubeMap hc a b ≫ (S.iso _ _).inv).app (op ⦋m⦌) t)) =
        c a b l (vertexSets t ∘ β.toOrderHom) := by
  rw [← vertexSets_map, ← S.chain_cubeMap hc]
  exact congrArg S.chain
    (ConcreteCategory.congr_hom ((cubeMap hc a b ≫ (S.iso _ _).inv).naturality β.op) t).symm

omit [EnrichedCategory SSet.{v} C] in
include hc in
private theorem apply_singleton (a : Fin (n + 1)) :
    ∀ m : ℕ, c a a m (fun _ => {a}) =
      SimplexFamily.unit (M := D.Map (X a) (X a)) m (D.one (X a)) m (𝟙 _)
  | 0 => hc.one a
  | _ + 1 => hc.eq_zero_of_not_injective fun h => Fin.zero_ne_one (h rfl)

/-- The simplicial functor of a family that satisfies the conditions `CubeFamily.IsFunctorial`. -/
private noncomputable def toFunctor :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  obj a := X a.as.down
  map a b := cubeMap hc a.as.down b.as.down ≫ (S.iso _ _).inv
  map_id a := by
    refine S.hom_ext_chain fun m z => ?_
    refine (S.chain_cubeMap hc (a := a.as.down) (b := a.as.down)
      ((eId SSet.{v} (vertex a.as.down)).app (op ⦋m⦌) z)).trans ?_
    rw [vertexSets_id, apply_singleton hc]
    exact (S.chain_id _ m z).symm
  map_comp a b d := by
    refine S.hom_ext_chain fun m z => ?_
    obtain ⟨s, t⟩ := z
    refine (S.chain_cubeMap hc (a := a.as.down) (b := d.as.down)
      ((eComp SSet.{v} (vertex a.as.down) (vertex b.as.down) (vertex d.as.down)).app (op ⦋m⦌)
        (s, t))).trans ?_
    rw [vertexSets_comp, hc.comp (isPathChain_vertexSets s) (isPathChain_vertexSets t)]
    refine Eq.trans (sum_congr rfl fun p _ => ?_) (S.chain_comp _ _).symm
    exact congrArg₂ _ (S.chain_map_cubeMap hc t _).symm (S.chain_map_cubeMap hc s _).symm

include hc in
/-- Every family that satisfies the conditions `CubeFamily.IsFunctorial` comes from a simplicial
functor. -/
theorem exists_cubeFamily_eq :
    ∃ F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C,
      (⟨fun j => F.obj (vertex j), S.cubeFamily F⟩ : Σ X, CubeFamily D X) = ⟨X, c⟩ := by
  refine ⟨S.toFunctor hc, Sigma.ext rfl (heq_of_eq ?_)⟩
  funext a b m x
  by_cases hx : IsPathChain a b x
  · obtain ⟨t, rfl⟩ := exists_vertexSets_eq hx
    exact (S.cubeFamily_vertexSets _ t).trans (S.chain_cubeMap hc t)
  · exact (S.cubeFamily_eq_zero _ hx).trans (hc.eq_zero hx).symm

/-- A simplicial functor is determined by its objects and by the chains of its values. -/
theorem cubeFamily_ext
    {F G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    (h : (⟨fun j => F.obj (vertex j), S.cubeFamily F⟩ : Σ X, CubeFamily D X) =
      ⟨fun j => G.obj (vertex j), S.cubeFamily G⟩) : F = G := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨X, Fm, F1, F2⟩ := F
  obtain ⟨Y, Gm, G1, G2⟩ := G
  obtain rfl : X = Y := funext fun a => congrFun h1 a.as.down
  congr 1
  funext a b
  refine S.hom_ext_chain fun m t => ?_
  have h3 := congrFun (congrFun₂ (congrFun (eq_of_heq h2) a.as.down) b.as.down m) (vertexSets t)
  exact (S.cubeFamily_vertexSets ⟨X, Fm, F1, F2⟩ t).symm.trans
    (h3.trans (S.cubeFamily_vertexSets ⟨X, Gm, G1, G2⟩ t))

/-- The elements of the restriction of a simplicial functor along a monotone map are given by the
images of the subsets. -/
theorem cubeFamily_functor_comp {l : ℕ} (α : Fin (l + 1) →o Fin (n + 1)) {a b : Fin (l + 1)}
    {x : Fin (m + 1) → Finset (Fin (l + 1))} (hx : IsPathChain a b x) :
    S.cubeFamily (EnrichedFunctor.comp SSet.{v} (functor α.uliftMap) F) a b m x =
      S.cubeFamily F (α a) (α b) m fun r => (x r).image α := by
  obtain ⟨t, rfl⟩ := exists_vertexSets_eq hx
  rw [cubeFamily_vertexSets, ← vertexSets_functorMap α t]
  exact (S.cubeFamily_vertexSets F (a := α a) (b := α b) _).symm

end CubeFamily

end SimplicialModel

end HigherAlgebra.DGCategory
