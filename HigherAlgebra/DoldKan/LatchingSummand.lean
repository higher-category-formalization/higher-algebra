module

public import HigherAlgebra.DoldKan.LatchingObjects
public import HigherAlgebra.Pointed.DistinguishedTriangles
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
import HigherAlgebra.Limits.LowerSetColimits
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Stable.SplitCofibers

/-!
# The latching object as a direct summand

Let `X` be a simplicial object of a stable quasicategory `C`. The simplicial object of the homotopy
category given by `X` has a splitting: `X n` is the coproduct of objects `N m`, one for each
surjection `[n] ⟶ [m]`. We prove that the map `a` from the `n`-th latching object of `X` to `X n` is
the inclusion of the coproduct of the summands for `m < n`
(`IsLatchingObject.exists_isColimit_cofan`). So `X n` is the coproduct of the latching object and of
`N n`, and the projection to `N n` is a cokernel of `a`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherAlgebra.Pointed (RepresentsCofiberSequence)
open SSet.HomotopyCategory (mk)
open CategoryTheory.SimplicialObject (Splitting)
open CategoryTheory.SimplicialObject.Splitting (IndexSet)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.AbelianSheafCohomology (homotopyCategoryFunctorNerveMapIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.DoldKan

section Splitting

variable {E : Type*} [Category* E] {Y : SimplicialObject E} (s : Splitting Y) {n : ℕ}

/-- Let `v` be a surjection from `[n]` to `[m]`. The object `Y m` is the coproduct of the summands
for the surjections from `[n]` which factor through `v`. -/
private theorem nonempty_isColimit_cofan_above (v : SurjectionPoset.{u} n) {V : E}
    (t : V ≅ Y.obj v.down.1) (j : ∀ q : {q // v ≤ q}, s.N q.1.down.1.unop.len ⟶ V)
    (h : ∀ (q : {q // v ≤ q}) (g : v.down.1.unop ⟶ q.1.down.1.unop), v.down.e ≫ g = q.1.down.e →
      j q ≫ t.hom = s.ι _ ≫ Y.map g.op) :
    Nonempty (IsColimit (Cofan.mk V j)) := by
  let e (B : IndexSet v.down.1) : {q : SurjectionPoset.{u} n // v ≤ q} :=
    ⟨⟨⟨B.1, v.down.e ≫ B.e, epi_comp _ _⟩⟩, B.e, rfl⟩
  have key (q : {q : SurjectionPoset.{u} n // v ≤ q}) : ∃ B, e B = q := by
    obtain ⟨⟨b, f, hf⟩, (g : _ ⟶ b.unop), (hg : v.down.e ≫ g = f)⟩ := q
    have : Epi g := epi_of_epi_fac hg
    subst hg
    exact ⟨⟨b, g, this⟩, rfl⟩
  have hj (B : IndexSet v.down.1) : j (e B) ≫ t.hom = (s.cofan _).inj B := h (e B) B.e rfl
  refine ⟨Cofan.IsColimit.mk _ (fun c ↦ t.hom ≫ s.desc _ fun B ↦ c.inj (e B)) (fun c q ↦ ?_)
    fun c m hm ↦ ?_⟩
  · obtain ⟨B, rfl⟩ := key q
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (hj B)).trans (s.ι_desc _ _ B)
  · refine (Iso.inv_comp_eq _).1 (s.hom_ext' _ _ fun B ↦ ?_)
    refine (congrArg (· ≫ _) (hj B)).symm.trans ((Category.assoc _ _ _).trans ?_)
    rw [Iso.hom_inv_id_assoc, s.ι_desc]
    exact hm (e B)

/-- The projections to the summands for the splitting of an isomorphic simplicial object. -/
theorem πSummand_ofIso [HasZeroMorphisms E] {Y' : SimplicialObject E} (φ : Y ≅ Y')
    {Δ : SimplexCategoryᵒᵖ} (A : IndexSet Δ) :
    (s.ofIso φ).πSummand A = φ.inv.app Δ ≫ s.πSummand A := by
  refine (s.ofIso φ).hom_ext' _ _ fun B ↦ ?_
  have hB : ((s.ofIso φ).cofan Δ).inj B ≫ φ.inv.app Δ = (s.cofan Δ).inj B :=
    (φ.app Δ).comp_inv_eq.2 ((s.cofan_inj_comp_app φ.hom B).symm)
  refine Eq.trans ?_ ((congrArg (· ≫ _) hB).symm.trans (Category.assoc _ _ _))
  by_cases h : A = B
  · subst h
    exact ((s.ofIso φ).cofan_inj_πSummand_eq_id A).trans (s.cofan_inj_πSummand_eq_id A).symm
  · exact ((s.ofIso φ).cofan_inj_πSummand_eq_zero _ _ h).trans
      (s.cofan_inj_πSummand_eq_zero _ _ h).symm

end Splitting

private theorem nonempty_isColimit_cokernelCofork {E : Type*} [Category* E] [Preadditive E]
    {L Y K : E} {a : L ⟶ Y} {π : Y ⟶ K} (w : a ≫ π = 0) {i : K ⟶ Y} (hi : i ≫ π = 𝟙 K)
    (h : ∀ {Z : E} (k : Y ⟶ Z), a ≫ k = 0 → i ≫ k = 0 → k = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k _ ↦ i ≫ k) (fun k hk ↦ ?_) fun k _ m hm ↦ ?_⟩
  · refine sub_eq_zero.1 (h _ ?_ ?_)
    · rw [Preadditive.comp_sub, reassoc_of% w, zero_comp, hk, sub_zero]
    · rw [Preadditive.comp_sub, reassoc_of% hi, sub_self]
  · rw [← hm, reassoc_of% hi]

variable {C : SSet.{u}} [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {n : ℕ} {Λ : smallNerve.{u} (surjections n).FullSubcategoryᵒᵖ ⟶ C}
  {a : mk (Λ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (identitySurjection n)))) ⟶
    mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌))))}

/-- The values of `Λ` on the partially ordered set of surjections are mapped to the values of
`X`. -/
private theorem IsLatchingObject.exists_natTrans (h : IsLatchingObject X n Λ a) :
    ∃ t : homotopyCategoryFunctor (nerveMap (SurjectionPoset.toSurjections.{u} n) ≫ Λ) ⟶
        SurjectionPoset.toSurjections.{u} n ⋙ AsSmall.down ⋙ surjectionTarget n ⋙ AsSmall.up ⋙
          homotopyCategoryFunctor X,
      (∀ p, ⊥ < p.unop → ∃ k : _ ≅ _, k.hom = t.app p) ∧ ∃ e : _ ≅ _, t.app (op ⊥) = e.hom ≫ a := by
  obtain ⟨-, α, hα, hα'⟩ := h
  let e := homotopyCategoryFunctorNerveMapIso (SurjectionPoset.toSurjections.{u} n) Λ
  let e' := homotopyCategoryFunctorNerveMapIso (smallFunctor.{u} (surjectionTarget n)) X
  refine ⟨e.hom ≫ Functor.whiskerLeft _ (homotopyCategoryFunctorMap α ≫ e'.hom), fun p hp ↦ ?_, ?_⟩
  · have := isIso_homotopyCategoryFunctorMap_app_of_constant α
      (smallFunctor.{u} (properSurjections n).ι)
      hα (AsSmall.up.obj ⟨op p.unop.surjection, SurjectionPoset.bot_lt_iff.1 hp⟩)
    have : IsIso ((homotopyCategoryFunctorMap α).app
      ((SurjectionPoset.toSurjections.{u} n).obj p)) := this
    exact ⟨e.app p ≪≫ @asIso _ _ _ _ _ this ≪≫ e'.app _, rfl⟩
  · refine ⟨e.app (op ⊥), congrArg (e.hom.app (op ⊥) ≫ ·) ?_⟩
    obtain ⟨h', he'⟩ := exists_homotopyCategoryFunctorNerveMapIso_hom_app_eq
      (smallFunctor.{u} (surjectionTarget n)) X (AsSmall.up.obj (identitySurjection n))
    refine (congrArg ((homotopyCategoryFunctorMap α).app _ ≫ ·) he').trans ?_
    exact ((represents_homotopyCategoryFunctorMap α _).comp_eqToHom hα' rfl _).trans
      (Category.id_comp a)

variable [Preadditive C.HomotopyCategory]

/-- The simplicial object of the homotopy category given by `X`. -/
noncomputable abbrev homotopySimplicialObject (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    SimplicialObject C.HomotopyCategory :=
  AsSmall.up ⋙ homotopyCategoryFunctor X

/-- The latching object is the coproduct of the summands of `X n` for the surjections to smaller
simplices, and `a` is the inclusion of this coproduct. -/
theorem IsLatchingObject.exists_isColimit_cofan (hC : IsStable C) (h : IsLatchingObject X n Λ a)
    (s : Splitting (homotopySimplicialObject X)) :
    ∃ j : ∀ A : {A : IndexSet (op ⦋n⦌) // A ≠ IndexSet.id _}, s.N A.1.1.unop.len ⟶
        mk (Λ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (identitySurjection n)))),
      (∀ A, j A ≫ a = (s.cofan (op ⦋n⦌)).inj A.1) ∧ Nonempty (IsColimit (Cofan.mk _ j)) := by
  let F := homotopyCategoryFunctor (nerveMap (SurjectionPoset.toSurjections n) ≫ Λ)
  obtain ⟨t, ht, e, he⟩ := h.exists_natTrans
  have hi (p : SurjectionPoset.{u} n) : ∃ i : s.N p.down.1.unop.len ⟶ F.obj (op p),
      ⊥ < p → i ≫ t.app (op p) = s.ι p.down.1.unop.len := by
    by_cases hp : ⊥ < p
    · obtain ⟨k, hk⟩ := ht (op p) hp
      exact ⟨s.ι p.down.1.unop.len ≫ k.inv, fun _ ↦ (congrArg (_ ≫ ·) hk.symm).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) k.inv_hom_id).trans (Category.comp_id _)⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose i hi using hi
  have hit {v p : SurjectionPoset.{u} n} (hp : ⊥ < p) (hvp : v ≤ p)
      (g : v.down.1.unop ⟶ p.down.1.unop) (hg : v.down.e ≫ g = p.down.e) :
      (i p ≫ F.map (homOfLE hvp).op) ≫ t.app (op v) =
        s.ι p.down.1.unop.len ≫ (homotopySimplicialObject X).map g.op := by
    rw [Category.assoc, t.naturality, ← Category.assoc, hi p hp]
    have hg' : (leOfHom (homOfLE hvp).op.unop).choose = g :=
      (cancel_epi v.down.e).1 ((leOfHom (homOfLE hvp).op.unop).choose_spec.trans hg.symm)
    exact congrArg (fun w : v.down.1.unop ⟶ p.down.1.unop ↦
      s.ι p.down.1.unop.len ≫ (homotopySimplicialObject X).map w.op) hg'
  obtain ⟨hc⟩ := hC.nonempty_isColimit_cofan_of_forall_lt _ i ⊥ (fun v hv ↦ by
    obtain ⟨k, hk⟩ := ht (op v) hv
    refine nonempty_isColimit_cofan_above s v k _ fun q g hg ↦ ?_
    exact (congrArg (_ ≫ ·) hk).trans (hit (hv.trans_le q.2) q.2 g hg))
      ((SurjectionPoset.isColimitDiagram_posetCocone_iff n Λ).2 h.1)
  have hA (A : {A : IndexSet (op ⦋n⦌) // A ≠ IndexSet.id _}) :
      (⊥ : SurjectionPoset.{u} n) < ⟨A.1⟩ :=
    bot_lt_iff_ne_bot.2 fun hA ↦ A.2 (congrArg ULift.down hA)
  have hA' (q : {q : SurjectionPoset.{u} n // ⊥ < q}) : q.1.down ≠ IndexSet.id _ :=
    fun hq ↦ q.2.ne' (ULift.ext hq)
  refine ⟨fun A ↦ (i ⟨A.1⟩ ≫ F.map (homOfLE (hA A).le).op) ≫ e.hom, fun A ↦ ?_,
    ⟨Cofan.IsColimit.mk _ (fun c ↦ e.inv ≫ Cofan.IsColimit.desc hc
      fun q ↦ c.inj ⟨q.1.down, hA' q⟩) (fun c A ↦ ?_) fun c m hm ↦ ?_⟩⟩
  · rw [Category.assoc, ← he]
    exact hit (hA A) (hA A).le A.1.e (Category.id_comp _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.hom_inv_id_assoc _)).trans ?_)
    exact Cofan.IsColimit.fac hc _ (⟨⟨A.1⟩, hA A⟩ : {q : SurjectionPoset.{u} n // ⊥ < q})
  · refine (Iso.eq_inv_comp _).2 (Cofan.IsColimit.hom_ext hc _ _ fun q ↦ ?_)
    refine Eq.trans ?_ ((hm ⟨q.1.down, hA' q⟩).trans (Cofan.IsColimit.fac hc
      (fun q ↦ c.inj ⟨q.1.down, hA' q⟩) q).symm)
    exact (Category.assoc _ _ _).symm

/-- The map from the latching object to `X n` has a left inverse in the homotopy category. -/
theorem IsLatchingObject.exists_comp_eq_id (hC : IsStable C) (h : IsLatchingObject X n Λ a)
    (s : Splitting (homotopySimplicialObject X)) : ∃ r, a ≫ r = 𝟙 _ := by
  classical
  obtain ⟨j, hj, ⟨hc⟩⟩ := h.exists_isColimit_cofan hC s
  refine ⟨s.desc _ fun A ↦ if hA : A ≠ IndexSet.id _ then j ⟨A, hA⟩ else 0,
    Cofan.IsColimit.hom_ext hc _ _ fun A ↦ ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hj A)).trans ?_)
  exact (s.ι_desc _ _ A.1).trans ((dite_eq_left A.2).trans (Category.comp_id _).symm)

/-- The projection of `X n` to the summand for the identity of `[n]` is a cokernel of the map from
the latching object. -/
theorem IsLatchingObject.exists_isColimit_cokernelCofork (hC : IsStable C)
    (h : IsLatchingObject X n Λ a) (s : Splitting (homotopySimplicialObject X)) :
    ∃ w : a ≫ s.πSummand (IndexSet.id (op ⦋n⦌)) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (s.πSummand (IndexSet.id (op ⦋n⦌))) w)) := by
  classical
  obtain ⟨j, hj, ⟨hc⟩⟩ := h.exists_isColimit_cofan hC s
  have w : a ≫ s.πSummand (IndexSet.id (op ⦋n⦌)) = 0 := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun A ↦ ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hj A)).trans ?_)
    exact (s.cofan_inj_πSummand_eq_zero A.1 _ A.2.symm).trans comp_zero.symm
  refine ⟨w, nonempty_isColimit_cokernelCofork w (s.cofan_inj_πSummand_eq_id _) fun k hk hk' ↦
    s.hom_ext' _ _ fun A ↦ Eq.trans ?_ comp_zero.symm⟩
  by_cases hA : A = IndexSet.id _
  · exact hA ▸ hk'
  · refine (congrArg (· ≫ k) (hj ⟨A, hA⟩)).symm.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (j ⟨A, hA⟩ ≫ ·) hk).trans comp_zero

/-- Every cofiber of the map from the latching object is a cokernel of this map in the homotopy
category. So it is isomorphic to the summand for the identity of `[n]` by exactly one isomorphism
which is compatible with the maps from `X n`. -/
theorem IsLatchingObject.existsUnique_iso [HasFiniteProducts C.HomotopyCategory] (hC : IsStable C)
    (h : IsLatchingObject X n Λ a) (s : Splitting (homotopySimplicialObject X))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {z : C _⦋0⦌}
    {q : mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌)))) ⟶ mk z}
    (hσ : RepresentsCofiberSequence σ a q) :
    (∃ w : a ≫ q = 0, Nonempty (IsColimit (CokernelCofork.ofπ q w))) ∧
      ∃! c : mk z ≅ s.N n, q ≫ c.hom = s.πSummand (IndexSet.id (op ⦋n⦌)) := by
  obtain ⟨r, hr⟩ := h.exists_comp_eq_id hC s
  have : IsSplitMono a := ⟨⟨r, hr⟩⟩
  obtain ⟨w, ⟨hq⟩⟩ := hC.exists_isColimit_cokernelCofork hσ
  obtain ⟨w', ⟨hπ⟩⟩ := h.exists_isColimit_cokernelCofork hC s
  refine ⟨⟨w, ⟨hq⟩⟩, hq.coconePointUniqueUpToIso hπ,
    hq.comp_coconePointUniqueUpToIso_hom hπ .one, fun c hc ↦ Iso.ext ?_⟩
  exact Cofork.IsColimit.hom_ext hq
    (hc.trans (hq.comp_coconePointUniqueUpToIso_hom hπ .one).symm)

end HigherAlgebra.DoldKan
