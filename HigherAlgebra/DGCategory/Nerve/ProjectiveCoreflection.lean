module

public import HigherAlgebra.DGCategory.Nerve.AdditiveFunctor
public import HigherAlgebra.DGCategory.Nerve.LowSimplices
public import HigherAlgebra.DGCategory.Nerve.ProjectiveColocalization
public import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.DGCategory.Nerve.Induced
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Homology.ProjectiveReplacement
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport

/-!
# The coreflection onto complexes of projective objects

Let `A` be an abelian category with enough projective objects. Let `N` be the differential graded
nerve of the bounded below chain complexes of projective objects of `A`, and let `M` be the
differential graded nerve of all bounded below chain complexes in `A`. We show that the inclusion
`j : N ⟶ M` is fully faithful and has a right adjoint, and that every right adjoint of `j` inverts
exactly the quasi-isomorphisms.

The right adjoint exists because every complex `X` receives a quasi-isomorphism from a complex of
projective objects, and this edge is colocalizing. The components of the counit are
quasi-isomorphisms, since the counit at `X` agrees with such an edge up to an isomorphism. A
quasi-isomorphism between two complexes of projective objects is invertible. So the statement about
the inverted edges follows from the naturality of the counit.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Localization
open HigherAlgebra.Quasicategory
open HigherToposTheory.AccessibleLocalization HigherToposTheory.SliceClassification
open HomologicalComplex (homologyMap)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Finset Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

private theorem isIso_iff_of_comp_eq {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ b}
    {r : b ⟶ d} {l : a ⟶ c} {g : c ⟶ d} (h : f ≫ r = l ≫ g) (_ : IsIso l) (_ : IsIso r) :
    IsIso f ↔ IsIso g := by
  rw [← isIso_comp_right_iff f r, h, isIso_comp_left_iff]

private theorem isIso_map_of_bijective {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : D ⥤ C) [J.Full] [J.Faithful] (H : C ⥤ E) {d g : D} {x : C} {c : J.obj g ⟶ x}
    {e : J.obj d ⟶ x} (hc : ∀ a, Function.Bijective fun f : a ⟶ g => J.map f ≫ c)
    (he : ∀ a, Function.Bijective fun f : J.obj a ⟶ J.obj d => f ≫ e) (_ : IsIso (H.map e)) :
    IsIso (H.map c) := by
  obtain ⟨l, hl⟩ := (hc d).2 e
  obtain ⟨k, hk⟩ := (he g).2 c
  obtain ⟨k, rfl⟩ := J.map_surjective k
  dsimp only at hl hk
  have hkl : k ≫ l = 𝟙 _ := (hc g).1 (by simp [hl, hk])
  have hlk : l ≫ k = 𝟙 _ := J.map_injective ((he d).1 (by simp [hl, hk]))
  have : IsIso k := ⟨l, hkl, hlk⟩
  rw [← hk, H.map_comp]
  infer_instance

/-! ### The inclusion -/

section Inclusion

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {Q : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ)}
  {Q' : ObjectProperty (ChainComplex A ℤ)}
  {N : (fullChainComplexDGCategory Q).NerveModel}
  {M : (fullChainComplexDGCategory Q').NerveModel}

/-- Let `Q` and `Q'` be corresponding properties of chain complexes of projective objects and of all
chain complexes. The inclusion of the complexes of projective objects is the inclusion of the full
subcategory on the complexes with projective terms. -/
theorem exists_iso_projectiveTerms
    (hQ : ∀ K, Q K ↔ Q' (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K))
    {j : N.toSSet ⟶ M.toSSet} (hj : ∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
      (M.equiv n (j.app (op ⦋n⦌) s)).1 =
        ⟨fun i => ⟨_, (hQ _).1 ((N.equiv n s).1.1 i).property⟩,
          (mapComplexFamily (isProjective A).ι (ofInduced (N.equiv n s).1)).2⟩) :
    ∃ e : N.toSSet ≅ (fullSubcategory M.toSSet M.projectiveTerms : SSet.{max u v}),
      e.hom ≫ (fullSubcategory M.toSSet M.projectiveTerms).ι = j := by
  obtain ⟨j', hj', hj₁, hj₂⟩ := exists_mono_nerve_of_fullSubcategory (fun K => (hQ K).1) N M
  obtain rfl : j' = j := M.hom_ext fun n s => Subtype.ext ((hj₁ n s).trans (hj n s).symm)
  have hr : SSet.Subcomplex.range j' = fullSubcategory M.toSSet M.projectiveTerms := by
    ext ⟨⟨n⟩⟩ t
    refine (hj₂ n t).trans ⟨fun H v => ?_, fun H i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
      intro k
      exact (congrArg (fun K : Q'.FullSubcategory => Projective (K.obj.X k))
        (M.vertex_map_const t i)).mpr ((H i).1 k)
    · have h (k) : Projective (((M.equiv n t).1.1 i).obj.X k) :=
        (congrArg (fun K : Q'.FullSubcategory => Projective (K.obj.X k))
          (M.vertex_map_const t i)).mp (H (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) k)
      exact ⟨h, (hQ _).2 ((M.equiv n t).1.1 i).property⟩
  exact ⟨asIso (SSet.Subcomplex.toRange j') ≪≫ SSet.Subcomplex.eqToIso hr, rfl⟩

end Inclusion

/-- The chain map of an edge `s` of the nerve is a quasi-isomorphism if and only if the entry
for the whole interval in the family of `s` is given by a quasi-isomorphism. -/
theorem exists_quasiIso_iff_edgeEquivFullChainMap {A : Type u} [Category.{v} A] [Preadditive A]
    [CategoryWithHomology A] {Q : ObjectProperty (ChainComplex A ℤ)}
    {M : (fullChainComplexDGCategory Q).NerveModel} {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y)
    {s : M.toSSet _⦋1⦌} (hs : E.edge = s) :
    (∃ f : ((M.equiv 1 s).1.1 0).obj ⟶ ((M.equiv 1 s).1.1 1).obj,
      (∀ k : ℤ, f.f k ≫ ((((M.equiv 1 s).1.1 1).obj).XIsoOfEq (add_zero k).symm).hom =
        (M.equiv 1 s).1.2 Finset.univ
          (by simp [DGNerve.HasEnds, Fin.forall_fin_two] :
            DGNerve.HasEnds Finset.univ (0 : Fin 2) 1 0) k) ∧ QuasiIso f) ↔
      QuasiIso (M.edgeEquivFullChainMap x y E).hom := by
  subst hs
  have h := (equiv_edge_eq_ofComposableArrows_fullChainMap E).trans
    (ofComposableArrows_fullChainMapEquivZeroCycles _)
  generalize (M.equiv 1 E.edge).1 = z at h ⊢
  subst h
  refine ⟨fun ⟨f, hf, hq⟩ => ?_, fun h => ⟨_, fun k => ?_, h⟩⟩
  · obtain rfl : f = (M.edgeEquivFullChainMap x y E).hom := by
      refine HomologicalComplex.hom_ext _ _ fun k => ?_
      refine (cancel_mono _).1 ((hf k).trans ?_)
      dsimp only
      rw [dite_eq_left (Finset.card_fin 2)]
      rfl
    exact hq
  · dsimp only
    rw [dite_eq_left (Finset.card_fin 2)]
    rfl

/-! ### The right adjoint -/

section Adjoint

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  (M : (fullChainComplexDGCategory (boundedBelow A)).NerveModel)

/-- The inclusion of the bounded below complexes of projective objects has a right adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_projectiveTerms_ι :
    ∃ G, IsQuasicategoryLeftAdjoint (fullSubcategory M.toSSet M.projectiveTerms).ι G := by
  have := M.quasicategory
  refine exists_isQuasicategoryLeftAdjoint_fullSubcategory_ι fun x => ?_
  obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (M.vertex x).property
  obtain ⟨R, f, hR, hR', hf⟩ := exists_quasiIso_projective _ a ha
  obtain ⟨r, hr⟩ := M.vertex_bijective.2 ⟨R, (boundedBelow_iff _).2 ⟨a, hR'⟩⟩
  obtain rfl : (M.vertex r).obj = R := congrArg (·.obj) hr
  refine ⟨r, (M.edgeEquivFullChainMap r x).symm (ObjectProperty.homMk f), hR,
    M.isColocalizing_of_quasiIso _ hR ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hf

variable {M}

omit [EnoughProjectives A] in
/-- Quasi-isomorphisms are detected by functors on the homotopy category of the nerve. -/
private theorem exists_quasiIso_iff :
    ∃ H : ℤ → M.toSSet.HomotopyCategory ⥤ A, ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
      QuasiIso (M.edgeEquivFullChainMap x y E).hom ↔ ∀ n, IsIso ((H n).map (homMk E)) := by
  obtain ⟨F, -, -, -, -, -, hF⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  refine ⟨fun n => F ⋙ HomotopyCategory.homologyFunctor A _ n, fun x y E => ?_⟩
  refine (quasiIso_iff _).trans (forall_congr' fun n => ?_)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors A (.down ℤ) n)
    (M.edgeEquivFullChainMap x y E).hom).symm.trans (Iff.of_eq (congrArg
      (fun a : Arrow _ => IsIso ((HomotopyCategory.homologyFunctor A _ n).map a.hom))
        (hF x y E))).symm

/-- A quasi-isomorphism between bounded below complexes of projective objects is invertible in the
homotopy category of the nerve. -/
theorem isIso_homMk_iff_quasiIso {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y)
    (hx : ∀ k, Projective ((M.vertex x).obj.X k)) (hy : ∀ k, Projective ((M.vertex y).obj.X k)) :
    IsIso (homMk E) ↔ QuasiIso (M.edgeEquivFullChainMap x y E).hom := by
  have := M.quasicategory
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨H, hH⟩ := M.exists_quasiIso_iff
    exact (hH _ _ E).2 fun n => inferInstance
  · have : IsIso (homMk (SSet.Edge.id y)) := by
      rw [SSet.HomotopyCategory.homMk_id]
      infer_instance
    obtain ⟨g, hg, hg'⟩ := (M.isColocalizing_of_quasiIso E hx h).exists_isIso
      (isColocalizing_of_isIso_homMk (SSet.Edge.id y)) hx hy
    rw [← hg']
    infer_instance

/-- Every right adjoint of the inclusion of the bounded below complexes of projective objects
inverts exactly the quasi-isomorphisms. -/
theorem isIso_homMk_map_iff_quasiIso {D : SSet.{max u v}} [D.Quasicategory]
    {j : D ⟶ M.toSSet} {G : M.toSSet ⟶ D} (h : IsQuasicategoryLeftAdjoint j G)
    (hj : SimplicialMap.IsFullyFaithful j)
    (hj' : ∀ x : M.toSSet _⦋0⦌, M.projectiveTerms (.mk x) ↔ ∃ d, j.app (op ⦋0⦌) d = x)
    {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
    IsIso (homMk (E.map G)) ↔ QuasiIso (M.edgeEquivFullChainMap x y E).hom := by
  have := M.quasicategory
  obtain ⟨H, hH⟩ := M.exists_quasiIso_iff
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  obtain ⟨ff⟩ := hj.ordinary
  have := ff.full
  have := ff.faithful
  -- The components of the counit are quasi-isomorphisms.
  have hc (x : M.toSSet _⦋0⦌) (n : ℤ) : IsIso ((H n).map (homMk (homEdge ε x))) := by
    obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (M.vertex x).property
    obtain ⟨R, f, hR, hR', hf⟩ := exists_quasiIso_projective _ a ha
    obtain ⟨r, hr⟩ := M.vertex_bijective.2 ⟨R, (boundedBelow_iff _).2 ⟨a, hR'⟩⟩
    obtain rfl : (M.vertex r).obj = R := congrArg (·.obj) hr
    let e := (M.edgeEquivFullChainMap r x).symm (ObjectProperty.homMk f)
    have he : QuasiIso (M.edgeEquivFullChainMap r x e).hom := by
      rw [Equiv.apply_symm_apply]
      exact hf
    obtain ⟨d, rfl⟩ := (hj' r).1 hR
    have he' := M.isColocalizing_of_quasiIso e hR he
    exact isIso_map_of_bijective (SSet.mapHomotopyCategory j) (H n) (d := .mk d)
      (g := .mk (G.app (op ⦋0⦌) x)) (c := homMk (homEdge ε x)) (e := homMk e)
      (fun a => hε (SSet.HomotopyCategory.objEquiv a) x)
      (fun a => he'.bijective_comp_homMk ((hj' _).2 ⟨SSet.HomotopyCategory.objEquiv a, rfl⟩))
        ((hH _ _ e).1 he n)
  have hG : IsIso (homMk (E.map G)) ↔ IsIso (homMk ((E.map G).map j)) :=
    ⟨fun _ => inferInstanceAs (IsIso ((SSet.mapHomotopyCategory j).map (homMk (E.map G)))),
      fun h => have : IsIso ((SSet.mapHomotopyCategory j).map (homMk (E.map G))) := h
        isIso_of_reflects_iso _ (SSet.mapHomotopyCategory j)⟩
  refine hG.trans ((isIso_homMk_iff_quasiIso _ ((hj' _).2 ⟨_, rfl⟩) ((hj' _).2 ⟨_, rfl⟩)).trans
    ((hH _ _ _).trans ((forall_congr' fun n => ?_).trans (hH _ _ E).symm)))
  exact isIso_iff_of_comp_eq (((H n).map_comp _ _).symm.trans
    ((congrArg _ (homEdge_naturality ε E)).trans ((H n).map_comp _ _))) (hc x n) (hc y n)

omit [EnoughProjectives A] in
/-- A complex of projective objects is bounded below if and only if it is bounded below as a complex
in the ambient category. -/
theorem boundedBelow_isProjective_iff (K : ChainComplex (isProjective A).FullSubcategory ℤ) :
    boundedBelow (isProjective A).FullSubcategory K ↔
      boundedBelow A (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K) := by
  refine Filter.eventually_congr (.of_forall fun n => ?_)
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h => congrArg (fun f => f.hom) h, fun h => ObjectProperty.hom_ext _ h⟩

omit [EnoughProjectives A] in
/-- The inclusion of the bounded below complexes of projective objects into all bounded below
complexes is fully faithful. -/
theorem isFullyFaithful_projectiveInclusion
    {N : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
    {j : N.toSSet ⟶ M.toSSet} (hj : ∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
      (M.equiv n (j.app (op ⦋n⦌) s)).1 =
        ⟨fun i => ⟨_, (boundedBelow_isProjective_iff _).1 ((N.equiv n s).1.1 i).property⟩,
          (mapComplexFamily (isProjective A).ι (ofInduced (N.equiv n s).1)).2⟩) :
    SimplicialMap.IsFullyFaithful j := by
  have := M.quasicategory
  have := N.quasicategory
  have : (fullSubcategory M.toSSet M.projectiveTerms : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨e, he⟩ := exists_iso_projectiveTerms boundedBelow_isProjective_iff hj
  rw [← he]
  exact isFullyFaithful_comp
    (isFullyFaithful_of_categoricalEquivalences (MorphismProperty.of_isIso _ e.hom))
    (isFullyFaithful_fullSubcategory_ι _)

/-- Let `A` have enough projective objects. The inclusion `j` of the bounded below complexes of
projective objects into all bounded below complexes has a right adjoint. Every right adjoint of `j`
inverts exactly the quasi-isomorphisms, and it is a localization at the quasi-isomorphisms. If `q`
is another localization at the quasi-isomorphisms, then `j ≫ q` is a categorical equivalence, and
the right adjoint factors through `q` by a categorical equivalence, up to homotopy. -/
theorem exists_rightAdjoint_and_isLocalizationAt_quasiIso
    {N : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
    {j : N.toSSet ⟶ M.toSSet} (hj : ∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
      (M.equiv n (j.app (op ⦋n⦌) s)).1 =
        ⟨fun i => ⟨_, (boundedBelow_isProjective_iff _).1 ((N.equiv n s).1.1 i).property⟩,
          (mapComplexFamily (isProjective A).ι (ofInduced (N.equiv n s).1)).2⟩) :
    (∃ G, IsQuasicategoryLeftAdjoint j G) ∧ ∀ G, IsQuasicategoryLeftAdjoint j G →
      (∀ {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y),
        IsIso (homMk (E.map G)) ↔ QuasiIso (M.edgeEquivFullChainMap x y E).hom) ∧
      IsLocalizationAt (fun x y E => QuasiIso (M.edgeEquivFullChainMap x y E).hom) G ∧
      ∀ (D : SSet.{max u v}) [D.Quasicategory] (q : M.toSSet ⟶ D),
        IsLocalizationAt (fun x y E => QuasiIso (M.edgeEquivFullChainMap x y E).hom) q →
          SSet.categoricalEquivalences (j ≫ q) ∧
            ∃ Φ : D ⟶ N.toSSet, SSet.categoricalEquivalences Φ ∧ AreHomotopic (q ≫ Φ) G := by
  have := M.quasicategory
  have := N.quasicategory
  have : (fullSubcategory M.toSSet M.projectiveTerms : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨e, he⟩ := exists_iso_projectiveTerms boundedBelow_isProjective_iff hj
  have hj₁ := isFullyFaithful_projectiveInclusion hj
  have hj₂ (x : M.toSSet _⦋0⦌) :
      M.projectiveTerms (.mk x) ↔ ∃ d, j.app (op ⦋0⦌) d = x := by
    rw [← he]
    refine ⟨fun h => ⟨e.inv.app _ ⟨x, (mem_fullSubcategory_obj_zero _ _).2 h⟩, ?_⟩, ?_⟩
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (e.inv_hom_id_app (op ⦋0⦌)) _)
    · rintro ⟨d, rfl⟩
      exact (mem_fullSubcategory_obj_zero _ _).1 (e.hom.app (op ⦋0⦌) d).2
  refine ⟨?_, fun G hG => ?_⟩
  · obtain ⟨G, hG⟩ := M.exists_isQuasicategoryLeftAdjoint_projectiveTerms_ι
    refine ⟨G ≫ e.inv, hG.of_endpointIso e (Iso.refl _) ?_ ?_⟩
    · rw [he, Iso.refl_hom, Category.comp_id]
    · rw [Category.assoc, e.inv_hom_id, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · have h {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :=
      isIso_homMk_map_iff_quasiIso hG hj₁ hj₂ E
    have hW : (fun x y E => QuasiIso (M.edgeEquivFullChainMap x y E).hom) =
        fun ⦃x y : M.toSSet _⦋0⦌⦄ (E : M.toSSet.Edge x y) => IsIso (homMk (E.map G)) := by
      funext x y E
      exact propext (h E).symm
    have hL := isLocalizationAt_of_isFullyFaithful_leftAdjoint hG hj₁
    refine ⟨h, hW ▸ hL, fun D _ q hq => ?_⟩
    rw [hW] at hq
    obtain ⟨Φ, hΦ⟩ := exists_areHomotopic_comp_of_isLocalizationAt hq hL.1
    exact ⟨categoricalEquivalences_leftAdjoint_comp hG hj₁ hq, Φ,
      categoricalEquivalences_of_isLocalizationAt hq hL hΦ, hΦ⟩

end Adjoint

end HigherAlgebra.DGCategory.NerveModel
