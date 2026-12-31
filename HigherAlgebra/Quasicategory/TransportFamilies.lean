module

public import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
public import HigherAlgebra.Quasicategory.EdgeTransport
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter5.AccessibleProducts
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Families of transports with prescribed ends

Let `p : X ⟶ S` be a coCartesian fibration of quasicategories and `g i : s ⟶ t i` a family of edges
of `S` with the same source. Suppose that transports along the edges `g i` form an equivalence from
the fiber over `s` to the product of the fibers over the vertices `t i`. Then a map from `B` to this
product is the end of a map from `B` to the fiber over `s` together with families of coCartesian
edges over the `g i`. These data are unique up to a contractible space of choices. We state this as
an extension property along every monomorphism `A ⟶ B`
(`exists_extension_of_categoricalEquivalences`).

For the proof, let `D` be the simplicial set of all these data. The map from `D` to the fiber over
`s` is a trivial fibration, because families of coCartesian edges extend. So the map from `D` to the
product of the fibers is an equivalence. It is also an isofibration, because the endpoints of the
edges of a quasicategory define an isofibration. So it is a trivial fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories hiding IsCocartesianEdge
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S A B : SSet.{u}} {p : X ⟶ S}

/-! ### Homotopies as maps to the simplicial set of edges -/

/-- A homotopy as a map to the simplicial set of edges. -/
private def toArrow (K : A ⊗ Δ[1] ⟶ X) : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  MonoidalClosed.curry ((β_ A Δ[1]).inv ≫ K)

/-- The homotopy given by a map to the simplicial set of edges. -/
private def ofArrow (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X) : A ⊗ Δ[1] ⟶ X :=
  (β_ A Δ[1]).hom ≫ MonoidalClosed.uncurry f

private theorem ofArrow_toArrow (K : A ⊗ Δ[1] ⟶ X) : ofArrow (toArrow K) = K := by
  rw [ofArrow, toArrow, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

private theorem toArrow_ofArrow (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    toArrow (ofArrow f) = f := by
  rw [ofArrow, toArrow, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]

private theorem ofArrow_comp (j : A ⟶ B) (f : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ofArrow (j ≫ f) = j ▷ Δ[1] ≫ ofArrow f := by
  rw [ofArrow, ofArrow, MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    BraidedCategory.braiding_naturality_left]

/-- The two endpoints of the map to the arrow object. -/
private theorem toArrow_endpoints (K : A ⊗ Δ[1] ⟶ X) :
    toArrow K ≫ arrowEndpoints X = lift (ι₀ ≫ K) (ι₁ ≫ K) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst, toArrow,
      curry_arrowEndpoint, CartesianMonoidalCategory.lift_fst,
      ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd, toArrow,
      curry_arrowEndpoint, CartesianMonoidalCategory.lift_snd,
      ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc]

/-- A homotopy extends along `j` with prescribed ends if `j` lifts against the endpoint map. -/
private theorem exists_homotopy_extension {j : A ⟶ B} (hj : HasLiftingProperty j (arrowEndpoints X))
    (K : A ⊗ Δ[1] ⟶ X) (x y : B ⟶ X) (h₀ : ι₀ ≫ K = j ≫ x) (h₁ : ι₁ ≫ K = j ≫ y) :
    ∃ L : B ⊗ Δ[1] ⟶ X, ι₀ ≫ L = x ∧ ι₁ ≫ L = y ∧ j ▷ Δ[1] ≫ L = K := by
  have sq : CommSq (toArrow K) j (arrowEndpoints X) (lift x y) := ⟨by
    rw [toArrow_endpoints, h₀, h₁, CartesianMonoidalCategory.comp_lift]⟩
  obtain ⟨⟨l⟩⟩ := hj.sq_hasLift sq
  have e := toArrow_endpoints (ofArrow l.l)
  rw [toArrow_ofArrow, l.fac_right] at e
  refine ⟨ofArrow l.l, ?_, ?_, ?_⟩
  · simpa using (congrArg (· ≫ fst _ _) e).symm
  · simpa using (congrArg (· ≫ snd _ _) e).symm
  · rw [← ofArrow_comp, l.fac_left, ofArrow_toArrow]

/-- A map from a cylinder to `Δ[1]` that respects the ends is the projection. -/
private theorem eq_snd (k : B ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}))
    (h₀ : ι₀ ≫ k = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : ι₁ ≫ k = SSet.const (stdSimplex.obj₀Equiv.symm 1)) : k = snd _ _ := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨b, z⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  have hv (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : B ⟶ (Δ[1] : SSet.{u})).app
      (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm i :=
    (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{u}).map f.op (stdSimplex.obj₀Equiv.symm i))
      (Subsingleton.elim _ (𝟙 _))).trans (by simp)
  fin_cases i
  · exact (congrArg (k.app _) (Prod.ext rfl (hv 0).symm)).trans
      ((ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) b).trans (hv 0))
  · exact (congrArg (k.app _) (Prod.ext rfl (hv 1).symm)).trans
      ((ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) b).trans (hv 1))

/-- A homotopy over an edge of the base extends along `j` with prescribed ends if `j` lifts against
the endpoint maps of all quasicategories. -/
private theorem exists_homotopy_extension_over [S.Quasicategory] [InnerFibration p]
    (g : (Δ[1] : SSet.{u}) ⟶ S) {j : A ⟶ B}
    (hj : ∀ Y : SSet.{u}, Y.Quasicategory → HasLiftingProperty j (arrowEndpoints Y))
    (K : A ⊗ Δ[1] ⟶ X) (hK : K ≫ p = snd _ _ ≫ g) (x y : B ⟶ X)
    (hx : x ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ g)
    (hy : y ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ g)
    (h₀ : ι₀ ≫ K = j ≫ x) (h₁ : ι₁ ≫ K = j ≫ y) :
    ∃ L : B ⊗ Δ[1] ⟶ X, ι₀ ≫ L = x ∧ ι₁ ≫ L = y ∧ j ▷ Δ[1] ≫ L = K ∧ L ≫ p = snd _ _ ≫ g := by
  let π : pullback p g ⟶ Δ[1] := pullback.snd p g
  have sq : IsPullback (pullback.fst p g) π p g := IsPullback.of_hasPullback _ _
  have : InnerFibration π := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  have : (pullback p g).Quasicategory := quasicategory_of_innerFibration π
  obtain ⟨L, a₀, a₁, a₂⟩ := exists_homotopy_extension (hj _ this) (sq.lift K _ hK)
    (sq.lift x _ hx) (sq.lift y _ hy)
    (by
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, h₀, Category.assoc, sq.lift_fst]
      · rw [Category.assoc, sq.lift_snd, ι₀_snd, Category.assoc, sq.lift_snd, SSet.comp_const])
    (by
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, h₁, Category.assoc, sq.lift_fst]
      · rw [Category.assoc, sq.lift_snd, ι₁_snd, Category.assoc, sq.lift_snd, SSet.comp_const])
  have hL : L ≫ π = snd _ _ := eq_snd _
    (by rw [← Category.assoc, a₀, sq.lift_snd]) (by rw [← Category.assoc, a₁, sq.lift_snd])
  refine ⟨L ≫ pullback.fst p g, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, a₀, sq.lift_fst]
  · rw [← Category.assoc, a₁, sq.lift_fst]
  · rw [← Category.assoc, a₂, sq.lift_fst]
  · rw [Category.assoc, sq.w, ← Category.assoc, hL]

/-! ### The simplicial set of families -/

/-- Maps to a fiber agree if they agree in the total space. -/
private theorem strictFiber_hom_ext {s : S _⦋0⦌} {f f' : A ⟶ strictFiber p s}
    (h : f ≫ pullback.fst _ _ = f' ≫ pullback.fst _ _) : f = f' :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map to the total space over a vertex is a map to the fiber. -/
private theorem exists_strictFiber_lift {s : S _⦋0⦌} (f : A ⟶ X) (h : f ≫ p = SSet.const s) :
    ∃ F : A ⟶ strictFiber p s, F ≫ pullback.fst _ _ = f :=
  have w : f ≫ p = stdSimplex.isTerminalObj₀.from A ≫ SSet.const s := by rw [h, SSet.comp_const]
  ⟨pullback.lift _ _ w, pullback.lift_fst _ _ _⟩

private theorem comp_fst_comp {s : S _⦋0⦌} (b : A ⟶ strictFiber p s) :
    (b ≫ pullback.fst _ _) ≫ p = SSet.const s := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

section Families

variable {s : S _⦋0⦌} {J : Type u} {t : J → S _⦋0⦌} (g : ∀ i, Edge s (t i))

variable (p s J) in
/-- Maps to the fiber over `s` with a family of homotopies indexed by `J`. -/
private noncomputable abbrev PreFamilies : SSet.{u} :=
  strictFiber p s ⊗ ∏ᶜ fun _ : J ↦ (ihom (Δ[1] : SSet.{u})).obj X

/-- The map to the fiber, as a map to the total space. -/
private noncomputable def start (f : A ⟶ PreFamilies p s J) : A ⟶ X :=
  f ≫ fst _ _ ≫ pullback.fst _ _

/-- The homotopies. -/
private noncomputable def member (f : A ⟶ PreFamilies p s J) (i : J) : A ⊗ Δ[1] ⟶ X :=
  ofArrow (f ≫ snd _ _ ≫ Pi.π _ i)

/-- The homotopies are families of coCartesian edges over the edges `g i` with the given start. -/
private def IsFamily (f : A ⟶ PreFamilies p s J) : Prop :=
  ∀ i, IsCocartesianFamily p (SSet.yonedaEquiv.symm (g i).edge) (member f i) ∧
    ι₀ ≫ member f i = start f

private theorem start_comp (k : A ⟶ B) (f : B ⟶ PreFamilies p s J) :
    start (k ≫ f) = k ≫ start f := by
  simp only [start, Category.assoc]

private theorem member_comp (k : A ⟶ B) (f : B ⟶ PreFamilies p s J) (i : J) :
    member (k ≫ f) i = k ▷ Δ[1] ≫ member f i := by
  rw [member, member, Category.assoc, ofArrow_comp]

variable {g}

/-- Families can be restricted along a map. -/
private theorem IsFamily.comp {f : B ⟶ PreFamilies p s J} (h : IsFamily g f) (k : A ⟶ B) :
    IsFamily g (k ≫ f) := fun i ↦ by
  rw [member_comp, start_comp, ← (h i).2]
  exact ⟨(h i).1.whiskerRight_comp k, by rw [SSet.ι₀_comp_assoc]⟩

/-- Homotopies agree if they agree on all simplices. -/
private theorem homotopy_ext {Y : SSet.{u}} {G H : A ⊗ Δ[1] ⟶ Y}
    (h : ∀ (n : ℕ) (k : (Δ[n] : SSet.{u}) ⟶ A), k ▷ Δ[1] ≫ G = k ▷ Δ[1] ≫ H) : G = H := by
  rw [← ofArrow_toArrow G, ← ofArrow_toArrow H]
  refine congrArg ofArrow ?_
  have key (G : A ⊗ Δ[1] ⟶ Y) {n : ℕ} (a : A _⦋n⦌) : (toArrow G).app _ a =
      SSet.yonedaEquiv (toArrow (SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ G)) := by
    rw [← ofArrow_toArrow G, ← ofArrow_comp, toArrow_ofArrow, toArrow_ofArrow,
      SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  ext ⟨⟨n⟩⟩ a
  exact (key G a).trans ((congrArg (fun K ↦ SSet.yonedaEquiv (toArrow K)) (h n _)).trans
    (key H a).symm)

/-- The conditions on a family can be checked on simplices. -/
private theorem IsFamily.of_forall {f : A ⟶ PreFamilies p s J}
    (h : ∀ (n : ℕ) (k : (Δ[n] : SSet.{u}) ⟶ A), IsFamily g (k ≫ f)) : IsFamily g f := by
  intro i
  refine ⟨⟨homotopy_ext fun n k ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · have := (h n k i).1.comp_eq
    rw [member_comp, Category.assoc] at this
    rw [this, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  · have := (h 0 (SSet.const a) i).1.isCocartesianEdge (SSet.yonedaEquiv (𝟙 _))
    rw [member_comp, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight] at this
    rwa [show (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) : (Δ[1] : SSet.{u}) ⟶ _) ≫
      SSet.const a = SSet.const a from SSet.comp_const _ _] at this
  · ext ⟨⟨n⟩⟩ a
    have := (h n (SSet.yonedaEquiv.symm a) i).2
    rw [member_comp, start_comp, SSet.ι₀_comp_assoc] at this
    have := congrArg SSet.yonedaEquiv this
    rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at this

variable (p g) in
/-- The simplicial set of maps to the fiber over `s` with families of coCartesian edges over the
edges `g i`. -/
private noncomputable def families : (PreFamilies p s J).Subcomplex where
  obj n := {z | ∀ (k : ℕ) (f : n ⟶ op ⦋k⦌),
    IsFamily g (SSet.yonedaEquiv.symm ((PreFamilies p s J).map f z))}
  map f z hz k f' := by
    have := hz k (f ≫ f')
    rwa [Functor.map_comp] at this

/-- The simplices of `families p g` are the families on a standard simplex. -/
private theorem mem_families {n : ℕ} (z : (PreFamilies p s J) _⦋n⦌) :
    z ∈ (families p g).obj (op ⦋n⦌) ↔ IsFamily g (SSet.yonedaEquiv.symm z) := by
  refine ⟨fun h ↦ ?_, fun h k f ↦ ?_⟩
  · have := h n (𝟙 _)
    rwa [show (PreFamilies p s J).map (𝟙 (op ⦋n⦌)) z = z by
      rw [CategoryTheory.Functor.map_id]; rfl] at this
  · exact SSet.yonedaEquiv_symm_naturality_left f.unop z ▸ h.comp _

private theorem isFamily_ι : IsFamily g (families p g).ι := .of_forall fun n k ↦ by
  obtain ⟨k, rfl⟩ := SSet.yonedaEquiv.symm.surjective k
  rw [SSet.yonedaEquiv_symm_comp]
  exact (mem_families _).1 k.2

/-- A family on `A` gives a map from `A` to `families p g`. -/
private theorem exists_comp_ι_eq {f : A ⟶ PreFamilies p s J} (h : IsFamily g f) :
    ∃ d : A ⟶ (families p g : SSet.{u}), d ≫ (families p g).ι = f := by
  refine ⟨Subcomplex.lift f ?_, rfl⟩
  rintro ⟨⟨n⟩⟩ _ ⟨a, rfl⟩
  refine (mem_families _).2 ?_
  have := h.comp (SSet.yonedaEquiv.symm a)
  rwa [SSet.yonedaEquiv_symm_comp] at this

/-- Maps to `families p g` agree if their starts and their members agree. -/
private theorem families_hom_ext {d d' : A ⟶ (families p g : SSet.{u})}
    (h : start (d ≫ (families p g).ι) = start (d' ≫ (families p g).ι))
    (h' : ∀ i, member (d ≫ (families p g).ι) i = member (d' ≫ (families p g).ι) i) : d = d' := by
  rw [← cancel_mono (families p g).ι]
  apply CartesianMonoidalCategory.hom_ext
  · refine strictFiber_hom_ext ?_
    rw [Category.assoc, Category.assoc]
    exact h
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    have := congrArg toArrow (h' i)
    rw [member, member, toArrow_ofArrow, toArrow_ofArrow] at this
    simpa only [Category.assoc] using this

/-- A map to the fiber over `s` with families of coCartesian edges is a map to `families p g`. -/
private theorem exists_families_lift (a : A ⟶ X) (ha : a ≫ p = SSet.const s)
    (K : J → (A ⊗ Δ[1] ⟶ X)) (hK : ∀ i, IsCocartesianFamily p (SSet.yonedaEquiv.symm (g i).edge)
      (K i) ∧ ι₀ ≫ K i = a) :
    ∃ d : A ⟶ (families p g : SSet.{u}), start (d ≫ (families p g).ι) = a ∧
      ∀ i, member (d ≫ (families p g).ι) i = K i := by
  obtain ⟨a', rfl⟩ := exists_strictFiber_lift a ha
  let f : A ⟶ PreFamilies p s J := lift a' (Pi.lift fun i ↦ toArrow (K i))
  have h₁ : start f = a' ≫ pullback.fst _ _ := by
    rw [start, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  have h₂ (i) : member f i = K i := by
    rw [member, ← Category.assoc, CartesianMonoidalCategory.lift_snd, Pi.lift_comp_π,
      ofArrow_toArrow]
  obtain ⟨d, hd⟩ := exists_comp_ι_eq (f := f) fun i ↦ by rw [h₁, h₂]; exact hK i
  exact ⟨d, by rw [hd, h₁], fun i ↦ by rw [hd, h₂]⟩

private theorem start_families_comp (d : A ⟶ (families p g : SSet.{u})) :
    start (d ≫ (families p g).ι) ≫ p = SSet.const s := by
  rw [start, ← Category.assoc (d ≫ _)]
  exact comp_fst_comp _

/-- The ends of the members of a family form a map to the fiber. -/
private theorem exists_target (i : J) : ∃ e : (families p g : SSet.{u}) ⟶ strictFiber p (t i),
    e ≫ pullback.fst _ _ = ι₁ ≫ member (families p g).ι i :=
  exists_strictFiber_lift _ (by
    rw [Category.assoc, (isFamily_ι i).1.comp_eq, ← Category.assoc, ι₁_snd,
      (const_one_comp_edge (g i) _)])

variable (p g) in
/-- The ends of the families. -/
private noncomputable def target (i : J) : (families p g : SSet.{u}) ⟶ strictFiber p (t i) :=
  (exists_target i).choose

/-- The end of a member of the family given by `d`. -/
private theorem target_comp (d : A ⟶ (families p g : SSet.{u})) (i : J) :
    (d ≫ target p g i) ≫ pullback.fst _ _ = ι₁ ≫ member (d ≫ (families p g).ι) i := by
  rw [Category.assoc, target, (exists_target i).choose_spec, member_comp, ← SSet.ι₁_comp_assoc]

/-- The end of a member, as a composite with the map to the product of the fibers. -/
private theorem lift_target_comp (d : A ⟶ (families p g : SSet.{u})) (i : J) :
    ((d ≫ Pi.lift (target p g)) ≫ Pi.π _ i) ≫ pullback.fst _ _ =
      ι₁ ≫ member (d ≫ (families p g).ι) i := by
  rw [← target_comp, Category.assoc d, Pi.lift_comp_π]

/-! ### The two projections -/

/-- The projection from the families to the fiber over `s` is a trivial fibration. -/
private theorem rlp_families_fst (hp : IsCocartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((families p g).ι ≫ fst _ _) := by
  intro A B j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hb : (b ≫ pullback.fst _ _) ≫ p = SSet.const s := comp_fst_comp _
  have e₁ : start (a ≫ (families p g).ι) = j ≫ b ≫ pullback.fst _ _ := by
    rw [← Category.assoc, ← sq.w, start]
    simp only [Category.assoc]
  choose L hL h₀ h₁ using fun i ↦ (isFamily_ι.comp a i).1.exists_extension hp j
    (hb.trans (const_zero_comp_edge (g i) _).symm) ((isFamily_ι.comp a i).2.trans e₁)
  obtain ⟨d, hd, hd'⟩ := exists_families_lift (b ≫ pullback.fst _ _) hb L fun i ↦ ⟨hL i, h₀ i⟩
  refine ⟨⟨⟨d, families_hom_ext ?_ fun i ↦ ?_, strictFiber_hom_ext ?_⟩⟩⟩
  · rw [Category.assoc, start_comp, hd, e₁]
  · rw [Category.assoc, member_comp, hd', h₁]
  · rw [← hd, start]
    simp only [Category.assoc]

/-- A lifting property of the ends. The map `j` lifts against the endpoint maps of quasicategories,
and every object of `B` is equivalent to one of `A`. -/
private theorem hasLiftingProperty_target [S.Quasicategory] [InnerFibration p] {j : A ⟶ B}
    (hj : ∀ Y : SSet.{u}, Y.Quasicategory → HasLiftingProperty j (arrowEndpoints Y))
    (hj' : HasLiftingProperty j (terminal.from (strictFiber p s)))
    (hr : ∀ y : B _⦋0⦌, ∃ (a : A _⦋0⦌) (h : Edge (j.app _ a) y), Nonempty h.InvStruct) :
    HasLiftingProperty j (Pi.lift (target p g)) := by
  refine ⟨fun {a x} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ (families p g).ι ≫ fst _ _) j (terminal.from (strictFiber p s))
    (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨⟨⟨b, hb, -⟩⟩⟩ := hj'.sq_hasLift sq'
  have hbp : (b ≫ pullback.fst _ _) ≫ p = SSet.const s := comp_fst_comp _
  have e₁ : start (a ≫ (families p g).ι) = j ≫ b ≫ pullback.fst _ _ := by
    rw [← Category.assoc, hb, start]
    simp only [Category.assoc]
  have e₂ (i) : ι₁ ≫ member (a ≫ (families p g).ι) i = j ≫ (x ≫ Pi.π _ i) ≫ pullback.fst _ _ := by
    rw [← lift_target_comp, sq.w]
    simp only [Category.assoc]
  choose L h₀ h₁ h₂ h₃ using fun i ↦ exists_homotopy_extension_over _ hj
    (member (a ≫ (families p g).ι) i) (isFamily_ι.comp a i).1.comp_eq (b ≫ pullback.fst _ _)
    ((x ≫ Pi.π _ i) ≫ pullback.fst _ _) (hbp.trans (const_zero_comp_edge (g i) _).symm)
    ((comp_fst_comp _).trans (const_one_comp_edge (g i) _).symm)
    ((isFamily_ι.comp a i).2.trans e₁) (e₂ i)
  obtain ⟨d, hd, hd'⟩ := exists_families_lift (b ≫ pullback.fst _ _) hbp L fun i ↦
    ⟨⟨h₃ i, fun y ↦ by
      obtain ⟨c, h, hi⟩ := hr y
      refine isCocartesianEdge_cylinder_of_invStruct (L i) h hi ?_
      have := (isFamily_ι.comp a i).1.isCocartesianEdge c
      rwa [← h₂ i, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        at this⟩, h₀ i⟩
  refine ⟨⟨⟨d, families_hom_ext ?_ fun i ↦ ?_, Pi.hom_ext _ _ fun i ↦ strictFiber_hom_ext ?_⟩⟩⟩
  · rw [Category.assoc, start_comp, hd, e₁]
  · rw [Category.assoc, member_comp, hd', h₂]
  · rw [lift_target_comp, hd', h₁]

/-- If transports along the edges `g i` form an equivalence, then the map from the families to the
product of the fibers over their ends is a trivial fibration. -/
private theorem rlp_lift_target [S.Quasicategory] (hp : IsCocartesianFibration p)
    {F : ∀ i, strictFiber p s ⟶ strictFiber p (t i)} {H : ∀ _ : J, strictFiber p s ⊗ Δ[1] ⟶ X}
    (hF : ∀ i, IsEdgeTransport p (g i) (F i) (H i)) (h : categoricalEquivalences (Pi.lift F)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift (target p g)) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf (s : S _⦋0⦌) : (strictFiber p s).Quasicategory := quasicategory_strictFiber s
  have : (∏ᶜ fun i ↦ strictFiber p (t i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ qf _
  have hE (Y : SSet.{u}) (hY : Y.Quasicategory) :=
    (quasicategoryIsofibrations_iff _).1 (quasicategoryIsofibrations_arrowEndpoints Y)
  have hs := (quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_terminal_from (strictFiber p s))
  have fib : quasicategoryIsofibrations (Pi.lift (target p g)) := by
    refine (quasicategoryIsofibrations_iff _).2 ⟨(innerFibration_iff _).2 ?_, ?_⟩
    · rintro A B j ⟨i, h₀, hn⟩
      have hm := horn_ι_mem_innerHornInclusions.{u} h₀ hn
      refine hasLiftingProperty_target (fun Y hY ↦ ?_) ?_ fun y ↦ ?_
      · have := (hE Y hY).1
        exact mem_innerFibrations (arrowEndpoints Y) _ hm
      · have := hs.1
        exact mem_innerFibrations (terminal.from (strictFiber p s)) _ hm
      · have hy : y ∈ (Λ[_ + 2, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [horn_obj_zero]; trivial
        exact ⟨⟨y, hy⟩, Edge.id y, ⟨Edge.InvStruct.invStructId y⟩⟩
    · refine hasLiftingProperty_target (fun Y hY ↦ (hE Y hY).2) hs.2 fun y ↦ ?_
      have hx : coherentIso.sourceInclusion.{u}.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)) =
          coherentIso.x₀ := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, coherentIso.sourceInclusion_eq_const,
          SSet.yonedaEquiv_const]
      obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective y
      refine ⟨SSet.yonedaEquiv (𝟙 _), ?_⟩
      rw [hx]
      obtain ⟨(_ | _)⟩ := w
      · exact ⟨Edge.id coherentIso.x₀, ⟨Edge.InvStruct.invStructId coherentIso.x₀⟩⟩
      · exact ⟨coherentIso.hom, ⟨coherentIso.invStructHom⟩⟩
  have equ : categoricalEquivalences (Pi.lift (target p g)) := by
    obtain ⟨σ, h₁, h₂⟩ := exists_families_lift (g := g) (pullback.fst p _)
      ((congrArg (· ≫ p) (Category.id_comp _).symm).trans (comp_fst_comp (𝟙 _))) H
      fun i ↦ ⟨⟨(hF i).comp_eq, (hF i).isCocartesianEdge⟩, (hF i).ι₀_comp⟩
    have e₁ : σ ≫ ((families p g).ι ≫ fst _ _) = 𝟙 _ := by
      refine strictFiber_hom_ext ?_
      refine Eq.trans ?_ (h₁.trans (Category.id_comp _).symm)
      simp only [start, Category.assoc]
    have e₂ : σ ≫ Pi.lift (target p g) = Pi.lift F := by
      refine Pi.hom_ext _ _ fun i ↦ strictFiber_hom_ext ?_
      rw [lift_target_comp, h₂, (hF i).ι₁_comp, Pi.lift_comp_π]
    have hσ : categoricalEquivalences σ := categoricalEquivalences.of_postcomp σ _
      (categoricalEquivalence_of_rlp_monomorphisms (rlp_families_fst hp))
      (e₁ ▸ categoricalEquivalences.id_mem _)
    exact categoricalEquivalences.of_precomp σ _ hσ (e₂ ▸ h)
  rw [← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categoricalFibrations_of_quasicategoryIsofibrations fib, equ⟩

end Families

/-- Let `g i : s ⟶ t i` be edges of `S`, and suppose that transports `F i` along them form an
equivalence from the fiber over `s` to the product of the fibers over the vertices `t i`. Let
`x i` be maps from `B` to these fibers. Families `K i` of coCartesian edges over the edges `g i`,
which are given on `A`, have a common start `a` and end at the restrictions of the maps `x i`,
extend along each monomorphism `A ⟶ B` to such families on `B`. For empty `A` this is an existence
statement. -/
theorem exists_extension_of_categoricalEquivalences [S.Quasicategory]
    (hp : IsCocartesianFibration p) {s : S _⦋0⦌} {J : Type u} {t : J → S _⦋0⦌}
    {g : ∀ i, Edge s (t i)} {F : ∀ i, strictFiber p s ⟶ strictFiber p (t i)}
    {H : ∀ _ : J, strictFiber p s ⊗ Δ[1] ⟶ X} (hF : ∀ i, IsEdgeTransport p (g i) (F i) (H i))
    (h : categoricalEquivalences (Pi.lift F)) (j : A ⟶ B) [Mono j]
    (x : ∀ i, B ⟶ strictFiber p (t i)) {a : A ⟶ X} (ha : a ≫ p = SSet.const s)
    {K : ∀ _ : J, A ⊗ Δ[1] ⟶ X}
    (hK : ∀ i, IsCocartesianFamily p (SSet.yonedaEquiv.symm (g i).edge) (K i))
    (h₀ : ∀ i, ι₀ ≫ K i = a) (h₁ : ∀ i, ι₁ ≫ K i = (j ≫ x i) ≫ pullback.fst _ _) :
    ∃ (b : B ⟶ X) (L : ∀ _ : J, B ⊗ Δ[1] ⟶ X), b ≫ p = SSet.const s ∧ j ≫ b = a ∧
      ∀ i, IsCocartesianFamily p (SSet.yonedaEquiv.symm (g i).edge) (L i) ∧ ι₀ ≫ L i = b ∧
        ι₁ ≫ L i = x i ≫ pullback.fst _ _ ∧ j ▷ Δ[1] ≫ L i = K i := by
  obtain ⟨d, hd, hd'⟩ := exists_families_lift a ha K fun i ↦ ⟨hK i, h₀ i⟩
  have sq : CommSq d j (Pi.lift (target p g)) (Pi.lift x) := ⟨by
    refine Pi.hom_ext _ _ fun i ↦ strictFiber_hom_ext ?_
    rw [lift_target_comp, hd', h₁, Category.assoc j (Pi.lift x), Pi.lift_comp_π]⟩
  obtain ⟨⟨⟨l, hl, hl'⟩⟩⟩ := (rlp_lift_target hp hF h j ‹_›).sq_hasLift sq
  refine ⟨start (l ≫ (families p g).ι), member (l ≫ (families p g).ι), start_families_comp l, ?_,
    fun i ↦ ⟨(isFamily_ι.comp l i).1, (isFamily_ι.comp l i).2, ?_, ?_⟩⟩
  · rw [← start_comp, ← Category.assoc, hl, hd]
  · rw [← lift_target_comp, hl', Pi.lift_comp_π]
  · rw [← member_comp, ← Category.assoc, hl, hd']

end HigherAlgebra.Quasicategory
