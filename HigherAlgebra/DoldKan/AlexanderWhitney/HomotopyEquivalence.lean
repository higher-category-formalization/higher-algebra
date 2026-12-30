module

public import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized
import HigherAlgebra.DoldKan.AlexanderWhitney.UniversalExample
import HigherAlgebra.Homology.MultiAdditiveTotalHomotopy

/-!
# The Alexander–Whitney map is a homotopy equivalence

Let `F` be a multi-additive functor and let `X j` be simplicial objects. We show that the normalized
Alexander–Whitney map of `F` is a homotopy equivalence. If the target of `F` has homology, then it
is a quasi-isomorphism. Neither exactness of `F` nor projectivity is needed.

The maps `freeInverse` of the universal example give a chain map `alexanderWhitneyInverse` from the
total complex to the alternating face map complex.

* The composite of the Alexander–Whitney map with this map comes from an endomorphism in the
  universal example that is the identity in degree `0`. So it is homotopic to the identity.
* The other composite is the identity on the normalized complexes. The reason is that a family of
  maps of simplices acts by zero on the normalized complexes if one of the maps is not injective. If
  the restrictions to the blocks are injective, then the degrees agree and the restrictions are
  identities. The identities occur with total coefficient `1`.
* The idempotents of the normalized complexes are homotopic to the identity, and the total complex
  preserves homotopies.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open scoped Simplicial DoldKan

universe v v' u u' w

namespace HigherAlgebra.DoldKan

variable {J : Type w} [Fintype J] [LinearOrder J]

section Eval

variable {A : J → Type u} [∀ j, Category.{v} (A j)] [∀ j, Preadditive (A j)] {B : Type u'}
  [Category.{v'} B] [Preadditive B] (F : (∀ j, A j) ⥤ B) (X : ∀ j, SimplicialObject (A j))

/-- The functor that sends formal sums of families of maps of simplices to maps between the values
of `F` on the terms of the simplicial objects `X j`. -/
private noncomputable abbrev eval : Free ℤ (J → SimplexCategoryᵒᵖ) ⥤ B :=
  freeLift (Functor.pi X ⋙ F)

omit [Fintype J] [LinearOrder J] in
private lemma eval_map_freeOp {p q : J → ℕ} (φ : ∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) :
    (eval F X).map (freeOp φ) = F.map (X := termFamily (fun j => K[X j]) p)
      (Y := termFamily (fun j => K[X j]) q) fun j => (X j).map (φ j).op :=
  freeLift_map_map (C := J → SimplexCategoryᵒᵖ) (X := fun j => op ⦋p j⦌) (Y := fun j => op ⦋q j⦌)
    (Functor.pi X ⋙ F) fun j => (φ j).op

private lemma map_d {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (Y : SimplicialObject C) (Y' : SimplicialObject D) (G : C ⥤ D) [G.Additive]
    (hY : ∀ n, G.obj (Y _⦋n⦌) = Y' _⦋n⦌)
    (h : ∀ (n : ℕ) (k : Fin (n + 2)), G.map (Y.δ k) = eqToHom (hY _) ≫ Y'.δ k ≫
      eqToHom (hY _).symm) (m n : ℕ) :
    G.map (K[Y].d m n) = eqToHom (hY m) ≫ K[Y'].d m n ≫ eqToHom (hY n).symm := by
  by_cases hmn : n + 1 = m
  · subst hmn
    rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq]
    simp only [Functor.map_sum, Functor.map_zsmul, h, Preadditive.sum_comp, Preadditive.comp_sum,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  · rw [K[Y].shape _ _ hmn, K[Y'].shape _ _ hmn, G.map_zero, zero_comp, comp_zero]

private lemma eval_map_d (m n : ℕ) :
    (eval F X).map (K[freeDiagonal J].d m n) = K[Functor.pi' X ⋙ F].d m n := by
  refine (map_d (freeDiagonal J) (Functor.pi' X ⋙ F) (eval F X) (fun _ => rfl) (fun n k => ?_)
    m n).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ((congrArg _ (freeDiagonal_map _)).trans (eval_map_freeOp F X _)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Fintype J] in
private lemma freeLift_map_partialDifferential (p : J → ℕ) (i j : J) :
    (freeLift (X j)).map (partialDifferential (fun j => K[freeSimplex J j]) p i j) =
      partialDifferential (fun j => K[X j]) p i j := by
  by_cases h : j = i
  · refine (congrArg _ (dite_eq_left h)).trans (Eq.trans ?_ (dite_eq_left h).symm)
    refine (map_d (freeSimplex J j) (X j) (freeLift (X j)) (fun _ => rfl) (fun n k => ?_) _ _).trans
      ((Category.id_comp _).trans (Category.comp_id _))
    exact (freeLift_map_map (X j) _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have key {a b : ℕ} (e : a = b) : (freeLift (X j)).map (K[freeSimplex J j].XIsoOfEq e).hom =
        (K[X j].XIsoOfEq e).hom := by
      subst e
      exact (freeLift (X j)).map_id _
    refine (congrArg _ (dite_eq_right h)).trans ((key ?_).trans ?_)
    · exact (Function.update_of_ne h _ _).symm
    · rw [partialDifferential, dite_eq_right h]

variable {F}

private lemma eval_map_freeDescDifferential (hF : IsMultiAdditive F) {m : ℕ} {Z : J → ℕ}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (freeTerm q ⟶ freeTerm Z)) (p : J → ℕ) :
    (eval F X).map (freeDescDifferential g p) = descDifferential F (fun j => K[X j])
      (Z := F.obj (termFamily (fun j => K[X j]) Z)) (fun q hq => (eval F X).map (g q hq)) p := by
  refine (descDifferential_comp_additive (F := freePi fun _ => SimplexCategoryᵒᵖ) (eval F X)
    (fun j => K[freeSimplex J j]) g p).symm.trans ?_
  rw [descDifferential_eq]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (descDifferential_eq (F := F)
    (fun j => K[X j]) (Z := F.obj (termFamily (fun j => K[X j]) Z))
    (fun q hq => (eval F X).map (g q hq)) p).symm
  split_ifs with h
  · refine congrArg (fun x => _ • x ≫ _) ?_
    refine (freeLift_map_freePi_map hF X _).trans (congrArg F.map (funext fun j => ?_))
    exact freeLift_map_partialDifferential X p i j
  · rfl

section Inverse

variable (hF : IsMultiAdditive F)
  {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ} (t : NatTotalComplexData F T)

/-- A homotopy inverse of the Alexander–Whitney map. -/
noncomputable def alexanderWhitneyInverse : (T.obj fun j => K[X j]) ⟶ K[Functor.pi' X ⋙ F] :=
  t.descHom (K := fun j => K[X j]) (fun m p hp => (eval F X).map (freeInverse m p hp))
    fun m p hp => by
      refine (congrArg (_ ≫ ·) (eval_map_d F X (m + 1) m).symm).trans ?_
      refine ((eval F X).map_comp _ _).symm.trans ?_
      exact (congrArg _ (freeInverse_comp_diagonalD m p hp)).trans
        (eval_map_freeDescDifferential X hF _ p)

/-- The terms of the homotopy inverse. -/
private lemma alexanderWhitneyInverse_f (m : ℕ) :
    (alexanderWhitneyInverse X hF t).f m =
      t.desc (K := fun j => K[X j]) fun p hp => (eval F X).map (freeInverse m p hp) :=
  t.descHom_f _ _ m

private lemma mapBlocks_eq {m : ℕ} (p : J → ℕ) (hp : ∑ j, p j = m) :
    mapBlocks X F p hp = (eval F X).map (freeOp (p := fun _ => m) (blockInclusion p hp)) :=
  (eval_map_freeOp F X _).symm

variable (J) in
/-- The composite of the Alexander–Whitney map with its inverse in the universal example. -/
private noncomputable def freeComp (m : ℕ) :
    freeTerm (fun _ : J => m) ⟶ freeTerm fun _ => m :=
  ∑ p ∈ (Finset.univ.piAntidiag m).attach,
    freeOp (blockInclusion p.1 (Finset.mem_piAntidiag.1 p.2).1) ≫ freeInverse m p.1
      (Finset.mem_piAntidiag.1 p.2).1

private lemma alexanderWhitney_comp_inverse_f (m : ℕ) :
    (alexanderWhitney hF t X ≫ alexanderWhitneyInverse X hF t).f m =
      (eval F X).map (freeComp J m) := by
  rw [HomologicalComplex.comp_f, alexanderWhitney_f, alexanderWhitneyInverse_f]
  refine (t.lift_comp_desc _ _).trans ?_
  rw [freeComp, Functor.map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mapBlocks_eq]
  exact ((eval F X).map_comp _ _).symm

end Inverse

end Eval

section Homotopy

private lemma eval_mat_map {p q : J → ℕ} (x : freeTerm p ⟶ freeTerm q) :
    (eval ((freePi fun _ : J => SimplexCategoryᵒᵖ) ⋙ Mat_.embedding _) (freeSimplex J)).map x =
      (Mat_.embedding _).map x := by
  refine DFunLike.congr_fun (freeTerm_addHom_ext
    (f := (eval ((freePi fun _ : J => SimplexCategoryᵒᵖ) ⋙ Mat_.embedding _)
      (freeSimplex J)).mapAddHom) (g := (Mat_.embedding _).mapAddHom) fun φ => ?_) x
  exact (eval_map_freeOp _ _ φ).trans (congrArg (Mat_.embedding _).map
    (freePi_map_map (C := fun _ : J => SimplexCategoryᵒᵖ) fun j => (φ j).op))

variable (J) in
/-- The composite of the Alexander–Whitney map with its inverse in the universal example. -/
private noncomputable def freeCompHom : K[freeDiagonal J] ⟶ K[freeDiagonal J] where
  f m := freeComp J m
  comm' := by
    rintro _ m rfl
    have hF := (isMultiAdditive_freePi fun _ : J => SimplexCategoryᵒᵖ).comp_additive
      (Mat_.embedding _)
    obtain ⟨T, ⟨t⟩⟩ := exists_natTotalComplexData_mat
      (isMultiAdditive_freePi fun _ : J => SimplexCategoryᵒᵖ)
    have h := (alexanderWhitney hF t (freeSimplex J) ≫
      alexanderWhitneyInverse (freeSimplex J) hF t).comm (m + 1) m
    rw [alexanderWhitney_comp_inverse_f, alexanderWhitney_comp_inverse_f, ← eval_map_d] at h
    refine (Mat_.embedding _).map_injective ?_
    refine (eval_mat_map (freeComp J (m + 1) ≫ diagonalD J m)).symm.trans
      (Eq.trans ?_ (eval_mat_map (diagonalD J m ≫ freeComp J m)))
    exact ((Functor.map_comp _ _ _).trans h).trans (Functor.map_comp _ _ _).symm

private lemma freeComp_zero : freeComp J 0 = 𝟙 _ := by
  have h : (0 : J → ℕ) ∈ Finset.univ.piAntidiag 0 := by simp
  rw [freeComp, Finset.sum_eq_single ⟨0, h⟩]
  · exact freeOp_comp_freeInverse_zero _ _ _
  · rintro ⟨p, hp⟩ - hne
    refine (hne (Subtype.ext (funext fun j => ?_))).elim
    exact Finset.sum_eq_zero_iff.1 (Finset.mem_piAntidiag.1 hp).1 j (Finset.mem_univ j)
  · simp

variable {A : J → Type u} [∀ j, Category.{v} (A j)] [∀ j, Preadditive (A j)] {B : Type u'}
  [Category.{v'} B] [Preadditive B] {F : (∀ j, A j) ⥤ B} (hF : IsMultiAdditive F)
  {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ} (t : NatTotalComplexData F T)
  (X : ∀ j, SimplicialObject (A j))

/-- The complex of the diagonal in the universal example gives the complex of the simplicial object
`Functor.pi' X ⋙ F`. -/
private noncomputable def evalIso :
    ((eval F X).mapHomologicalComplex (ComplexShape.down ℕ)).obj K[freeDiagonal J] ≅
      K[Functor.pi' X ⋙ F] :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun m n _ =>
    (Category.id_comp _).trans ((eval_map_d F X m n).symm.trans (Category.comp_id _).symm)

/-- The composite of the Alexander–Whitney map with its inverse is homotopic to the identity. -/
theorem nonempty_homotopy_alexanderWhitney_comp_inverse :
    Nonempty (Homotopy (alexanderWhitney hF t X ≫ alexanderWhitneyInverse X hF t) (𝟙 _)) := by
  obtain ⟨h⟩ := nonempty_homotopy_zero (freeCompHom J - 𝟙 _) (sub_eq_zero.2 freeComp_zero)
  have h := (eval F X).mapHomotopy ((Homotopy.equivSubZero (f := freeCompHom J)).symm h)
  have h := (h.compRight (evalIso X).hom).compLeft (evalIso X).inv
  refine ⟨(Homotopy.ofEq ?_).trans (h.trans (.ofEq ?_))⟩
  · ext m
    refine (alexanderWhitney_comp_inverse_f X hF t m).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

variable {X} {L : ∀ j, ChainComplex (A j) ℕ} (s : ∀ j, Normalization (X j) (L j))
  {M : ChainComplex B ℕ} (sB : Normalization (Functor.pi' X ⋙ F) M)

/-- A homotopy inverse of the normalized Alexander–Whitney map. -/
noncomputable def normalizedAlexanderWhitneyInverse : T.obj L ⟶ M :=
  T.map (X := L) (Y := fun j => K[X j]) (fun j => (s j).i) ≫ alexanderWhitneyInverse X hF t ≫ sB.r

/-- The part of a family of maps of simplices between the normalized terms of degrees `p` and
`q`. -/
private noncomputable def normalizedOp {m : ℕ} (p q : J → ℕ) (hq : ∑ j, q j = m) :
    (freeTerm p ⟶ freeTerm fun _ => m) →+
      (F.obj (termFamily L p) ⟶ F.obj (termFamily L q)) :=
  let f : F.obj (termFamily L p) ⟶ (eval F X).obj (freeTerm p) :=
    F.map (X := termFamily L p) (Y := termFamily (fun j => K[X j]) p) fun j => (s j).i.f (p j)
  let g : (eval F X).obj (freeTerm fun _ => m) ⟶ F.obj (termFamily L q) :=
    F.map (X := termFamily (fun j => K[X j]) fun _ => m) (Y := termFamily L q) fun j =>
      (X j).map (blockInclusion q hq j).op ≫ (s j).r.f (q j)
  ((Preadditive.leftComp _ f).comp (Preadditive.rightComp _ g)).comp (eval F X).mapAddHom

private lemma normalizedOp_freeOp {m : ℕ} (p q : J → ℕ) (hq : ∑ j, q j = m)
    (φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌) :
    normalizedOp (F := F) s p q hq (freeOp φ) =
      F.map (X := termFamily L p) (Y := termFamily L q) fun j =>
        (s j).i.f (p j) ≫ (X j).map (blockInclusion q hq j ≫ φ j).op ≫ (s j).r.f (q j) := by
  refine (congrArg (fun x => _ ≫ x ≫ _) (eval_map_freeOp F X φ)).trans ?_
  refine (congrArg (_ ≫ ·) (F.map_comp _ _).symm).trans ((F.map_comp _ _).symm.trans ?_)
  refine congrArg F.map (funext fun j => congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((X j).map_comp _ _).symm)

include hF in
private lemma normalizedOp_freeInverse {m : ℕ} (p q : J → ℕ) (hp : ∑ j, p j = m)
    (hq : ∑ j, q j = m) :
    normalizedOp (F := F) s p q hq (freeInverse m p hp) = t.ι L m p hp ≫ t.π L m q hq := by
  have h₀ (φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌) (h : ∃ j, ¬ Mono (blockInclusion q hq j ≫ φ j)) :
      normalizedOp (F := F) s p q hq (freeOp φ) = 0 := by
    obtain ⟨j, hj⟩ := h
    refine (normalizedOp_freeOp s p q hq φ).trans (hF.map_eq_zero _ j ?_)
    exact (congrArg (_ ≫ ·) ((s j).map_comp_r_f_eq_zero _ hj)).trans comp_zero
  by_cases hpq : p = q
  · subst hpq
    rw [t.ι_π]
    refine map_freeInverse_eq hp _ _ (fun φ h => ?_) h₀
    refine (normalizedOp_freeOp s p p hq φ).trans ((congrArg F.map (funext fun j => ?_)).trans
      (F.map_id _))
    rw [h j]
    refine (congrArg (fun x => _ ≫ x ≫ _) ((X j).map_id _)).trans ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((s j).i_f_r_f (p j))
  · rw [t.ι_π_of_ne L m hq hp hpq]
    -- The degrees have the same sum, so one of the degrees `q j` is larger than `p j`.
    obtain ⟨j, hj⟩ : ∃ j, p j < q j := by
      by_contra! h
      exact hpq (funext fun j => ((Finset.sum_eq_sum_iff_of_le fun j _ => h j).1
        (hq.trans hp.symm) j (Finset.mem_univ j)).symm)
    have h (φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌) : ∃ j, ¬ Mono (blockInclusion q hq j ≫ φ j) :=
      ⟨j, fun _ => (SimplexCategory.len_le_of_mono (blockInclusion q hq j ≫ φ j)).not_gt hj⟩
    exact map_freeInverse_eq hp _ _ (fun φ _ => h₀ φ (h φ)) fun φ _ => h₀ φ (h φ)

/-- The normalized Alexander–Whitney map is a left inverse of the map in the other direction. -/
theorem normalizedAlexanderWhitneyInverse_comp :
    normalizedAlexanderWhitneyInverse hF t s sB ≫ normalizedAlexanderWhitney hF t s sB = 𝟙 _ := by
  simp only [normalizedAlexanderWhitneyInverse, Category.assoc]
  rw [r_comp_normalizedAlexanderWhitney]
  ext m
  refine t.hom_ext_π fun q hq => t.hom_ext fun p hp => ?_
  refine Eq.trans ?_ ((normalizedOp_freeInverse hF t s p q hp hq).trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  have h := congrArg (fun x => (alexanderWhitneyInverse X hF t).f m ≫ x ≫ t.π L m q hq)
    (alexanderWhitney_comp_map_r_f hF t s m)
  rw [t.lift_π, alexanderWhitneyInverse_f] at h
  simp only [Category.assoc] at h
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [alexanderWhitneyInverse_f, ← Category.assoc (t.ι L m p hp), t.ι_map, Category.assoc]
  refine (congrArg (fun x => _ ≫ _ ≫ x) h).trans ?_
  exact congrArg (_ ≫ ·) (t.ι_desc_assoc _ p hp _)

/-- The normalized Alexander–Whitney map is a homotopy equivalence. -/
theorem exists_homotopyEquiv_hom_eq_normalizedAlexanderWhitney :
    ∃ e : HomotopyEquiv M (T.obj L), e.hom = normalizedAlexanderWhitney hF t s sB := by
  obtain ⟨h⟩ := nonempty_homotopy_alexanderWhitney_comp_inverse hF t X
  obtain ⟨h'⟩ := t.nonempty_homotopy_map hF (K := fun j => K[X j]) (L := fun j => K[X j])
    (f := fun j => (s j).r ≫ (s j).i) (g := 𝟙 _) fun j =>
      (Homotopy.ofEq (s j).r_i).trans (AlgebraicTopology.DoldKan.homotopyPInftyToId (X j))
  refine ⟨⟨normalizedAlexanderWhitney hF t s sB, normalizedAlexanderWhitneyInverse hF t s sB, ?_,
    .ofEq (normalizedAlexanderWhitneyInverse_comp hF t s sB)⟩, rfl⟩
  have h₁ := (h'.compRight (alexanderWhitneyInverse X hF t ≫ sB.r)).compLeft
    (sB.i ≫ alexanderWhitney hF t X)
  have h₂ := (h.compRight sB.r).compLeft sB.i
  refine (Homotopy.ofEq ?_).trans (h₁.trans ((Homotopy.ofEq ?_).trans (h₂.trans (.ofEq ?_))))
  · have hN : normalizedAlexanderWhitney hF t s sB = sB.i ≫ alexanderWhitney hF t X ≫
        T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r := by
      rw [← r_comp_normalizedAlexanderWhitney hF t s sB, sB.retract_assoc]
    simp only [hN, normalizedAlexanderWhitneyInverse, Category.assoc]
    rw [← T.map_comp_assoc]
    rfl
  · rw [T.map_id, Category.id_comp]
    simp only [Category.assoc]
  · rw [Category.id_comp, sB.retract]

/-- The normalized Alexander–Whitney map is a quasi-isomorphism. -/
theorem quasiIso_normalizedAlexanderWhitney [CategoryWithHomology B] :
    QuasiIso (normalizedAlexanderWhitney hF t s sB) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_hom_eq_normalizedAlexanderWhitney hF t s sB
  exact he ▸ e.quasiIso_hom

end Homotopy

end HigherAlgebra.DoldKan
