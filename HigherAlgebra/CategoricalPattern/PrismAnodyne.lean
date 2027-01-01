module

public import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
public import HigherToposTheory.Chapter3.MarkedPrismGenerators
public import HigherToposTheory.Chapter1.IntervalEndomorphisms

/-!
# Initial marked prisms over a categorical pattern

HA Lemma B.1.10. The proof uses HTT’s interval-right filtration. The theorems
`flatPrismLeft` and `markedPrismLeft` put the interval first as in the book.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u w

namespace HigherAlgebra.PatternPrism

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

private abbrev forgetBase (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) :=
  (markedEdgesIn MS).ι ⋙ Over.forget _

private theorem cobase {U V X Y : MarkedSSet.{u}} {i : U ⟶ V} {j : X ⟶ Y}
    {a : U ⟶ X} {b : V ⟶ Y} (sq : IsPushout i a b j)
    (f : Y.obj ⟶ S) (hf : ∀ e ∈ Y.marked, e ≫ f ∈ MS)
    (hi : patternAnodyne MS T p (MarkedOver.cell i (b.hom ≫ f)
      (fun e he ↦ by rw [← Category.assoc]; exact hf _ (b.map_mem he)))) :
    patternAnodyne MS T p (MarkedOver.cell j f hf) := by
  let l := MarkedOver.cell i (b.hom ≫ f)
    (fun e he ↦ by rw [← Category.assoc]; exact hf _ (b.map_mem he))
  let r := MarkedOver.cell j f hf
  let g : Arrow.mk l ⟶ Arrow.mk r := Arrow.homMk
    (ObjectProperty.homMk (Over.homMk a (MarkedSSet.hom_ext (by
      change a.hom ≫ j.hom ≫ f = i.hom ≫ b.hom ≫ f
      rw [← Category.assoc, ← Category.assoc, ← MarkedSSet.comp_hom,
        ← MarkedSSet.comp_hom, sq.w]))))
    (ObjectProperty.homMk (Over.homMk b (MarkedSSet.hom_ext rfl)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w.symm))
  have h : IsPushout l g.left g.right r :=
    IsPushout.of_map_of_faithful (forgetBase MS) sq
  exact MorphismProperty.of_isPushout h.flip hi

private abbrev box (m : ℕ) := flat.obj Δ[m] ⊗ sharp.obj (Δ[1] : SSet.{u})

private theorem stepPushout {m : ℕ} (k : Fin (m + 1)) (hm : 0 < m)
    {U V : MarkedSSet.{u}} (i : U ⟶ V)
    (a : U ⟶ (box m).comap (prismStage m (k.val + 1)).ι)
    (b : V ⟶ (box m).comap (prismStage m k.val).ι)
    (h : IsPushout i.hom a.hom b.hom (Subcomplex.homOfLE (prismStage_step_le k))) :
    IsPushout i a b ((box m).comapHomOfLE (prismStage_step_le k)) := by
  refine isPushout_of_isPushout_hom h ?_
  rintro e ⟨⟨x, hx⟩, -⟩
  refine Or.inr (Or.inl ⟨Subcomplex.lift (e ≫ (prismStage m k.val).ι)
    ?_, ⟨⟨x, hx⟩, trivial⟩, rfl⟩)
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  apply (show initialPrism m ≤ prismStage m (k.val + 1) from le_sup_left) _
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((mem_boundary_iff_notMem_range _).2 ?_))
  have hv (j : Fin 2) : (SSet.yonedaEquiv (e ≫ (prismStage m k.val).ι)).1 j = x 0 := by
    change SSet.yonedaEquiv ((e ≫ (prismStage m k.val).ι) ≫ fst _ _) j = _
    change SSet.const x = (e ≫ (prismStage m k.val).ι) ≫ fst Δ[m] Δ[1] at hx
    rw [← hx]
    rfl
  by_cases h₀ : (x 0).val = 0
  · refine ⟨Fin.last m, ?_⟩
    rintro ⟨j, hj⟩
    have := congrArg Fin.val ((hv j).symm.trans hj)
    simp only [Fin.val_last] at this
    omega
  · refine ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    exact h₀ (congrArg Fin.val ((hv j).symm.trans hj))

/-- The triangle with vertices (0,0), (0,1), (m+1,1) in base-first order. -/
abbrev triangle (m : ℕ) : (Δ[2] : SSet.{u}) ⟶ Δ[m + 1] ⊗ Δ[1] :=
  stdSimplexOuterTriangle m ≫ prismSimplex (m := m + 1) 0

private theorem restrict {Y : MarkedSSet.{u}} {f : Y.obj ⟶ S}
    (hf : ∀ e ∈ Y.marked, e ≫ f ∈ MS) (Z : Y.obj.Subcomplex) :
    ∀ e ∈ (Y.comap Z.ι).marked, e ≫ Z.ι ≫ f ∈ MS := by
  intro e he
  rw [← Category.assoc]
  exact hf _ he

private def attach {Y V : MarkedSSet.{u}} {C D : Y.obj.Subcomplex} (h : C ≤ D)
    {U : SSet.{u}} (i : U ⟶ V.obj) (a : U ⟶ C) (b : V ⟶ Y.comap D.ι)
    (sq : IsPushout i a b.hom (Subcomplex.homOfLE h)) : V.comap i ⟶ Y.comap C.ι where
  hom := a
  map_mem {e} he := by
    have he' := b.map_mem (e := e ≫ i) he
    rw [Category.assoc, sq.w, ← Category.assoc] at he'
    exact he'

private theorem step (m : ℕ) (k : Fin (m + 2))
    (f : Δ[m + 1] ⊗ Δ[1] ⟶ S) (hf : ∀ e ∈ (box (m + 1)).marked, e ≫ f ∈ MS)
    (ht : triangle m ≫ f ∈ T) :
    patternAnodyne MS T p (MarkedOver.cell ((box (m + 1)).comapHomOfLE (prismStage_step_le k))
      ((prismStage (m + 1) k.val).ι ≫ f)
      (restrict (Y := box (m + 1)) hf _)) := by
  let X := (box (m + 1)).comap (prismStage (m + 1) (k.val + 1)).ι
  let Y := (box (m + 1)).comap (prismStage (m + 1) k.val).ι
  let v := (prismStage (m + 1) k.val).lift _ (prismSimplex_range_le_stage k)
  by_cases hk : k = 0
  · subst k
    let V := ofEdges (Δ[m + 2] : SSet.{u}) {stdSimplexInitialEdge (m + 1)}
    let b : V ⟶ Y := ofEdgesLift _ Y v (by
      rintro e (rfl : e = stdSimplexInitialEdge (m + 1))
      refine ⟨⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩, trivial⟩
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j <;> rfl)
    let a : V.comap Λ[m + 2, 0].ι ⟶ X :=
      attach (Y := box (m + 1)) (prismStage_step_le (m := m + 1) 0) _ _ b
        (prismStage_isPushout (m := m + 1) 0)
    refine cobase (stepPushout (m := m + 1) 0 (by omega) (V.comapHom Λ[m + 2, 0].ι)
      a b (prismStage_isPushout (m := m + 1) 0)) _ _ (patternAnodyneGenerators_le _ (.outerHorn m _ ?_ _))
    exact ht
  · refine cobase (stepPushout k (by omega) (flat.map (horn (m + 2) k.castSucc).ι)
      ((flatHomEquiv _ X).symm (prismAttachingMap k)) ((flatHomEquiv _ Y).symm v)
      (prismStage_isPushout k)) _ _ (patternAnodyneGenerators_le _
        (.innerHorn _ k.castSucc (show 0 < k from Fin.pos_of_ne_zero hk) (Fin.castSucc_lt_last _) _ _))

private def vertex : (Δ[0] : SSet.{u}) ⟶ (initialPrism 0 : SSet.{u}) :=
  (initialPrism 0).lift (stdSimplex.δ 1 ≫ prismSimplex (Fin.last 0)) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
    rw [initialEndpoint, stdSimplex.mem_face_iff]
    intro j
    fin_cases j
    exact Finset.mem_singleton.mpr rfl)

private theorem vertex_inv :
    stdSimplex.isTerminalObj₀.from (initialPrism 0 : SSet.{u}) ≫ vertex.{u} = 𝟙 _ := by
  apply (cancel_mono (initialPrism 0).ι).mp
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply NatTrans.ext
    funext d
    obtain ⟨⟨d⟩⟩ := d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x, hx⟩ := x
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
    · apply stdSimplex.ext
      intro j
      exact (show x.2 j = 0 from Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).1 hx j)).symm
    · rw [boundary_zero] at hx
      exact False.elim hx

private def interval : sharp.obj Δ[1] ⟶ box.{u} 0 :=
  ⟨prismSimplex (Fin.last 0), fun _ ↦
    ⟨⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩, trivial⟩⟩

private instance : IsIso interval.{u} := by
  let c : box.{u} 0 ⟶ sharp.obj Δ[1] := ⟨snd Δ[0] Δ[1], fun _ ↦ trivial⟩
  refine ⟨⟨c, MarkedSSet.hom_ext prismSimplex_zero_snd, MarkedSSet.hom_ext ?_⟩⟩
  change snd Δ[0] Δ[1] ≫ prismSimplex (Fin.last 0) = 𝟙 _
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, prismSimplex_zero_snd, Category.comp_id, Category.id_comp]

private def point : sharp.obj Δ[0] ⟶ (box.{u} 0).comap (initialPrism 0).ι :=
  ⟨vertex, fun _ ↦ ⟨⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩, trivial⟩⟩

private instance : IsIso point.{u} := by
  let c : (box.{u} 0).comap (initialPrism 0).ι ⟶ sharp.obj Δ[0] :=
    ⟨stdSimplex.isTerminalObj₀.from _, fun _ ↦ trivial⟩
  exact ⟨⟨c, MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _),
    MarkedSSet.hom_ext vertex_inv⟩⟩

private theorem zero (f : Δ[0] ⊗ Δ[1] ⟶ S) (hf : ∀ e ∈ (box 0).marked, e ≫ f ∈ MS) :
    patternAnodyne MS T p (MarkedOver.cell ((box 0).comapHom (initialPrism 0).ι) f hf) :=
  cobase (i := sharp.map (stdSimplex.δ (1 : Fin 2))) (a := point) (b := interval)
    (IsPushout.of_vert_isIso ⟨rfl⟩) f hf (patternAnodyneGenerators_le _ (.edge _ _))


private theorem stageEnd {Y : MarkedSSet.{u}} (f : Y.obj ⟶ S)
    (hf : ∀ e ∈ Y.marked, e ≫ f ∈ MS) (Z : Y.obj.Subcomplex) (hz : Z = ⊤) :
    patternAnodyne MS T p (MarkedOver.cell (Y.comapHom Z.ι) f hf) := by
  subst Z
  have : IsIso (MarkedOver.cell (Y.comapHom (⊤ : Y.obj.Subcomplex).ι) f hf) := by
    have : IsIso ((forgetBase MS).map (MarkedOver.cell (Y.comapHom (⊤ : Y.obj.Subcomplex).ι) f hf)) :=
      isIso_comapHom_top Y
    exact isIso_of_reflects_iso _ (forgetBase MS)
  exact (patternAnodyne MS T p).of_isIso _

/-- The boundary case of HA B.1.10. In dimension zero only the edge condition is needed. -/
theorem boundaryCase (n : ℕ) (f : Δ[n] ⊗ Δ[1] ⟶ S)
    (hf : ∀ e ∈ (flat.obj Δ[n] ⊗ sharp.obj Δ[1]).marked, e ≫ f ∈ MS)
    (ht : ∀ m (h : n = m + 1), triangle m ≫ (h ▸ f) ∈ T) :
    patternAnodyne MS T p (MarkedOver.cell
      ((flat.obj Δ[n] ⊗ sharp.obj Δ[1]).comapHom (initialPrism n).ι) f hf) := by
  cases n with
  | zero => exact zero f hf
  | succ m =>
    have aux (j : ℕ) (hj : j ≤ m + 2) :
        patternAnodyne MS T p (MarkedOver.cell
          ((box (m + 1)).comapHom (prismStage (m + 1) j).ι) f hf) := by
      induction j with
      | zero => exact stageEnd _ _ _ (prismStage_end _)
      | succ j ih =>
        exact (patternAnodyne MS T p).comp_mem _ _
          (step m ⟨j, hj⟩ f hf (ht m rfl)) (ih (by omega))
    have h := aux (m + 2) le_rfl
    rw [prismStage_start] at h
    exact h

open MorphismProperty

private theorem coproduct {J : Type u} {U V : J → MarkedSSet.{u}} {X Y : MarkedSSet.{u}}
    (i : ∀ j, U j ⟶ V j) (g : X ⟶ Y) (a : ∀ j, U j ⟶ X) (b : ∀ j, V j ⟶ Y)
    (ha : IsColimit (Cofan.mk X a)) (hb : IsColimit (Cofan.mk Y b))
    (w : ∀ j, a j ≫ g = i j ≫ b j)
    (f : Y.obj ⟶ S) (hf : ∀ e ∈ Y.marked, e ≫ f ∈ MS)
    (hi : ∀ j, patternAnodyne MS T p (MarkedOver.cell (i j) ((b j).hom ≫ f)
      (fun e he ↦ by rw [← Category.assoc]; exact hf _ ((b j).map_mem he)))) :
    patternAnodyne MS T p (MarkedOver.cell g f hf) := by
  let l (j : J) := Arrow.mk (MarkedOver.cell (i j) ((b j).hom ≫ f)
    (fun e he ↦ by rw [← Category.assoc]; exact hf _ ((b j).map_mem he)))
  let r := Arrow.mk (MarkedOver.cell g f hf)
  let α (j : J) : (l j).left ⟶ r.left :=
    ObjectProperty.homMk (Over.homMk (a j) (MarkedSSet.hom_ext (by
      change (a j).hom ≫ g.hom ≫ f = (i j).hom ≫ (b j).hom ≫ f
      rw [← Category.assoc, ← Category.assoc, ← MarkedSSet.comp_hom,
        ← MarkedSSet.comp_hom, w])))
  let β (j : J) : (l j).right ⟶ r.right :=
    ObjectProperty.homMk (Over.homMk (b j) (MarkedSSet.hom_ext rfl))
  have hα : IsColimit (Cofan.mk r.left α) :=
    isColimitOfReflects (forgetBase MS)
      ((isColimitMapCoconeCofanMkEquiv (forgetBase MS) _ α).symm ha)
  have hβ : IsColimit (Cofan.mk r.right β) :=
    isColimitOfReflects (forgetBase MS)
      ((isColimitMapCoconeCofanMkEquiv (forgetBase MS) _ β).symm hb)
  exact IsStableUnderColimitsOfShape.condition (W := patternAnodyne MS T p)
    _ _ _ _ hα hβ (Discrete.natTrans fun j ↦ (l j.as).hom) (fun j ↦ hi j.as)
    r.hom (fun j ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (w j.as)))

private theorem chain {Y : MarkedSSet.{u}} (f : Y.obj ⟶ S)
    (hf : ∀ e ∈ Y.marked, e ≫ f ∈ MS) (U : ℕ →o Y.obj.Subcomplex)
    (hu : ⨆ n, U n = ⊤)
    (hs : ∀ n, patternAnodyne MS T p (MarkedOver.cell
      (Y.comapHomOfLE (U.monotone (Nat.le_succ n))) ((U (n+1)).ι ≫ f)
      (restrict hf _))) :
    patternAnodyne MS T p (MarkedOver.cell (Y.comapHom (U 0).ι) f hf) := by
  let R (Z : Y.obj.Subcomplex) : MarkedOver MS :=
    ⟨MarkedSSetOver.mk (Y.comap Z.ι) (Z.ι ≫ f), restrict hf Z⟩
  let map {Z Z' : Y.obj.Subcomplex} (h : Z ≤ Z') : R Z ⟶ R Z' :=
    MarkedOver.cell (Y.comapHomOfLE h) (Z'.ι ≫ f) (restrict hf Z')
  let F : ℕ ⥤ MarkedOver MS :=
    { obj n := R (U n)
      map h := map (U.monotone (leOfHom h))
      map_id _ := MarkedOver.hom_ext rfl
      map_comp _ _ := MarkedOver.hom_ext rfl }
  let c : Cocone F :=
    { pt := R (⨆ n, U n)
      ι := { app n := map (le_iSup U n)
             naturality _ _ _ := MarkedOver.hom_ext rfl } }
  have hc : IsColimit c := by
    apply isColimitOfReflects (forgetBase MS)
    refine isColimitOfIsColimitForget _
      (isColimitOfPreserves Subcomplex.toSSetFunctor
        (CompleteLattice.colimitCocone U.monotone.functor).isColimit) ?_
    intro e he
    have hmem : SSet.yonedaEquiv (e ≫ (⨆ n, U n).ι) ∈ (⨆ n, U n).obj (op ⦋1⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e).2
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact Or.inl ⟨n, Subcomplex.lift (e ≫ (⨆ n, U n).ι) (by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]; exact hn), he, rfl⟩
  let W := patternAnodyne MS T p
  let tc : W.TransfiniteCompositionOfShape ℕ (map (le_iSup U 0)) :=
    { F := F
      isoBot := Iso.refl _
      incl := c.ι
      isColimit := hc
      map_mem j _ := hs j }
  have := IsStableUnderTransfiniteComposition.shrink₀.{u} W
  exact W.comp_mem _ _ (W.transfiniteCompositionsOfShape_le ℕ _ tc.mem)
    (stageEnd (Y := Y) f hf _ hu)

open SSet.relativeCellComplexOfMono

variable {B : SSet.{u}}

/-- The relative triangle condition of B.1.10. The zero-dimensional triangle is
degenerate and the proof needs no condition on it. -/
def Triangles (B₀ : B.Subcomplex) (f : B ⊗ Δ[1] ⟶ S)
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) : Prop :=
  ∀ (m : ℕ) (σ : Δ[m + 1] ⟶ B), SSet.yonedaEquiv σ ∉ B₀.obj (op ⦋m + 1⦌) →
    triangle m ≫ σ ▷ Δ[1] ≫ f ∈ T

private abbrev stages (B₀ : B.Subcomplex) : ℕ →o (B ⊗ Δ[1]).Subcomplex where
  toFun n := (skeletonOfMono B₀.ι n).unionProd initialEndpoint
  monotone' _ _ h := unionProd_mono_left ((skeletonOfMono B₀.ι).monotone h) _

private theorem cellTriangle (B₀ : B.Subcomplex) (f : B ⊗ Δ[1] ⟶ S)
    (ht : Triangles B₀ f T) (d : ℕ) (c : Cell B₀.ι d) :
    ∀ m (h : d = m + 1), triangle m ≫
      (h ▸ (c.ιSigmaStdSimplex ▷ Δ[1] ≫ skeletonAttach B₀ d ▷ Δ[1] ≫ f)) ∈ T := by
  rintro m rfl
  change triangle m ≫ c.ιSigmaStdSimplex ▷ Δ[1] ≫ skeletonAttach B₀ _ ▷ Δ[1] ≫ f ∈ T
  rw [← Category.assoc (c.ιSigmaStdSimplex ▷ Δ[1]), ← comp_whiskerRight,
    skeletonAttach, Cell.ι_b_ι]
  apply ht
  intro h
  apply c.notMem
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm c.simplex) ∈ _ at h
  rw [Equiv.apply_symm_apply] at h
  exact ⟨⟨c.simplex, h⟩, rfl⟩

private theorem skeletonStep (B₀ : B.Subcomplex) (f : B ⊗ Δ[1] ⟶ S)
    (hf : ∀ e ∈ (flat.obj B ⊗ sharp.obj Δ[1]).marked, e ≫ f ∈ MS)
    (ht : Triangles B₀ f T) (d : ℕ) :
    patternAnodyne MS T p (MarkedOver.cell
      ((flat.obj B ⊗ sharp.obj Δ[1]).comapHomOfLE ((stages B₀).monotone (Nat.le_succ d)))
      ((stages B₀ (d+1)).ι ≫ f) (restrict (Y := flat.obj B ⊗ sharp.obj Δ[1]) hf _)) := by
  let i := B₀.ι
  let Q := sigmaStdSimplex i d
  let Q₀ := Subcomplex.range (l i d)
  let I := sharp.obj (Δ[1] : SSet.{u})
  let Z := initialEndpoint.{u}
  have hQ : IsColimit (Cofan.mk Q fun c : Cell i d ↦ c.ιSigmaStdSimplex) :=
    coproductIsCoproduct _
  refine cobase (isPushout_markedPrism_attach (skeletonAttach B₀ d) Q₀
    (skeletonOfMono i d) (skeletonOfMono i (d + 1)) I Z (skeletonAttach_mem_range_l B₀ d)
    (mem_skeletonOfMono_succ B₀ d) (skeletonAttach_injective B₀ d)
    (range_skeletonAttach_unionProd_le B₀ d Z) (range_skeletonAttach_le B₀ d Z)
    ((stages B₀).monotone (Nat.le_succ d))).flip _ _ ?_
  let e : tensorLeft I ≅ tensorRight I :=
    NatIso.ofComponents (fun X ↦ β_ I X) (fun g ↦ BraidedCategory.braiding_naturality_right I g)
  let : PreservesColimitsOfSize.{u,u} (tensorRight I) :=
    ((ihom.adjunction I).ofNatIsoLeft e).leftAdjoint_preservesColimits
  refine coproduct (fun _ : Cell i d ↦ (box d).comapHom (initialPrism d).ι) _ _ _
    (isColimitMarkedCofanRestrict hQ I (fun _ ↦ (boundary d).unionProd Z)
      (Q₀.unionProd Z) (fun c ↦ preimage_unionProd_ιSigmaStdSimplex B₀ d c Z))
    (isColimitCofanMkObjOfIsColimit (flat ⋙ tensorRight I) _ _ hQ)
    (fun _ ↦ rfl) _ _ ?_
  intro c
  exact boundaryCase d _ _ (cellTriangle B₀ f ht d c)

/-- HA B.1.10 for an arbitrary subcomplex, with the induced flat marking. -/
theorem flatPrism (B₀ : B.Subcomplex) (f : B ⊗ Δ[1] ⟶ S)
    (hf : ∀ e ∈ (flat.obj B ⊗ sharp.obj Δ[1]).marked, e ≫ f ∈ MS)
    (ht : Triangles B₀ f T) :
    patternAnodyne MS T p (MarkedOver.cell
      ((flat.obj B ⊗ sharp.obj Δ[1]).comapHom (B₀.unionProd initialEndpoint).ι) f hf) := by
  have hu : ⨆ n, stages B₀ n = ⊤ := by
    apply top_unique
    intro k z _
    have hz : z.1 ∈ (⨆ n, skeletonOfMono B₀.ι n).obj k := by
      rw [iSup_skeletonOfMono]
      trivial
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hz ⊢
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hn)⟩
  have h := chain (Y := flat.obj B ⊗ sharp.obj Δ[1]) (p := p) f hf (stages B₀) hu
    (skeletonStep B₀ f hf ht)
  have h₀ : stages B₀ 0 = B₀.unionProd initialEndpoint := by
    change (skeletonOfMono B₀.ι 0).unionProd _ = _
    rw [skeletonOfMono_zero, show Subcomplex.range B₀.ι = B₀ from Subfunctor.range_ι _]
  change patternAnodyne MS T p (MarkedOver.cell
    ((flat.obj B ⊗ sharp.obj Δ[1]).comapHom (stages B₀ 0).ι) f hf) at h
  erw [h₀] at h
  exact h

/-- Marked-pair form of B.1.10. The smaller object has the induced marking.
All additional marks in the base must already lie in the smaller object. -/
theorem markedPrism (X : MarkedSSet.{u}) (B₀ : X.obj.Subcomplex)
    (marks : ∀ e ∈ X.marked, SSet.yonedaEquiv e ∈ B₀.obj (op ⦋1⦌))
    (f : X.obj ⊗ Δ[1] ⟶ S) (hf : ∀ e ∈ (X ⊗ sharp.obj Δ[1]).marked, e ≫ f ∈ MS)
    (ht : Triangles B₀ f T) :
    patternAnodyne MS T p (MarkedOver.cell
      ((X ⊗ sharp.obj Δ[1]).comapHom (B₀.unionProd initialEndpoint).ι) f hf) := by
  let Y := flat.obj X.obj ⊗ sharp.obj (Δ[1] : SSet.{u})
  let Z := X ⊗ sharp.obj (Δ[1] : SSet.{u})
  let L := B₀.unionProd initialEndpoint
  let b : Y ⟶ Z := ⟨𝟙 _, fun he ↦
    ⟨((flatHomEquiv X.obj X).symm (𝟙 _)).map_mem he.1, trivial⟩⟩
  let a : Y.comap L.ι ⟶ Z.comap L.ι := ⟨𝟙 _, fun he ↦ b.map_mem he⟩
  have sq : IsPushout (Y.comapHom L.ι) a b (Z.comapHom L.ι) := by
    refine isPushout_of_isPushout_hom ?_ ?_
    · exact (show IsPushout L.ι (𝟙 _) (𝟙 _) L.ι from IsPushout.of_vert_isIso ⟨by simp⟩)
    · intro e he
      refine Or.inr (Or.inl ⟨L.lift e ?_, he, rfl⟩)
      erw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (marks _ he.1))
  refine cobase sq f hf ?_
  exact flatPrism B₀ f (fun e he ↦ hf _ (b.map_mem he)) ht

/-- The edge hypothesis in HA B.1.10 gives the structure map of the marked prism. -/
theorem preservesMarks (hp : IsCategoricalPattern S MS T K p) (f : B ⊗ Δ[1] ⟶ S)
    (hv : ∀ x : B _⦋0⦌, lift (SSet.const x) (𝟙 Δ[1]) ≫ f ∈ MS) :
    ∀ e ∈ (flat.obj B ⊗ sharp.obj Δ[1]).marked, e ≫ f ∈ MS := by
  rintro e ⟨⟨x, hx⟩, -⟩
  change Δ[1] ⟶ B ⊗ Δ[1] at e
  change SSet.const x = e ≫ fst B Δ[1] at hx
  rcases stdSimplex_one_edge_eq_id_or_const (e ≫ snd _ _) with h | ⟨i, h⟩
  · have he : e = lift (SSet.const x) (𝟙 Δ[1]) :=
      CartesianMonoidalCategory.hom_ext _ _ (hx.symm.trans (lift_fst _ _).symm)
        (h.trans (lift_snd _ _).symm)
    subst e
    exact hv x
  · have he : e = SSet.const (Y := B ⊗ Δ[1]) (x, stdSimplex.obj₀Equiv.symm i) :=
      CartesianMonoidalCategory.hom_ext _ _ hx.symm h
    subst e
    erw [SSet.const_comp]
    exact hp.const_mem _

private theorem swap (X : MarkedSSet.{u}) (B₀ : X.obj.Subcomplex)
    (f : Δ[1] ⊗ X.obj ⟶ S) (hf : ∀ e ∈ (sharp.obj Δ[1] ⊗ X).marked, e ≫ f ∈ MS)
    (h : patternAnodyne MS T p (MarkedOver.cell
      ((X ⊗ sharp.obj Δ[1]).comapHom (B₀.unionProd initialEndpoint).ι)
      ((β_ X.obj Δ[1]).hom ≫ f)
      (fun e he ↦ hf (e ≫ (β_ X.obj Δ[1]).hom) ⟨he.2, he.1⟩))) :
    patternAnodyne MS T p (MarkedOver.cell
      ((sharp.obj Δ[1] ⊗ X).comapHom (initialEndpoint.unionProd B₀).ι) f hf) := by
  let Y := X ⊗ sharp.obj (Δ[1] : SSet.{u})
  let Z := sharp.obj (Δ[1] : SSet.{u}) ⊗ X
  let b : Y ⟶ Z := ⟨(β_ X.obj Δ[1]).hom, fun he ↦ ⟨he.2, he.1⟩⟩
  let a : Y.comap (B₀.unionProd initialEndpoint).ι ⟶ Z.comap (initialEndpoint.unionProd B₀).ι :=
    ⟨(Subcomplex.unionProd.symmIso B₀ initialEndpoint).hom, fun he ↦ ⟨he.2, he.1⟩⟩
  refine cobase (a := a) (b := b) ?_ f hf h
  refine isPushout_of_isPushout_hom ?_ ?_
  · have : IsIso a.hom := (Subcomplex.unionProd.symmIso B₀ initialEndpoint).isIso_hom
    have : IsIso b.hom := (β_ X.obj Δ[1]).isIso_hom
    exact IsPushout.of_vert_isIso ⟨rfl⟩
  · intro e he
    exact Or.inl ⟨e ≫ (β_ Δ[1] X.obj).hom, ⟨he.2, he.1⟩, rfl⟩

/-- The marked-pair version with the interval first, as in the application to B.1.9. -/
theorem markedPrismLeft (X : MarkedSSet.{u}) (B₀ : X.obj.Subcomplex)
    (marks : ∀ e ∈ X.marked, SSet.yonedaEquiv e ∈ B₀.obj (op ⦋1⦌))
    (f : Δ[1] ⊗ X.obj ⟶ S) (hf : ∀ e ∈ (sharp.obj Δ[1] ⊗ X).marked, e ≫ f ∈ MS)
    (ht : Triangles B₀ ((β_ X.obj Δ[1]).hom ≫ f) T) :
    patternAnodyne MS T p (MarkedOver.cell
      ((sharp.obj Δ[1] ⊗ X).comapHom (initialEndpoint.unionProd B₀).ι) f hf) :=
  swap X B₀ f hf (markedPrism X B₀ marks _ _ ht)

/-- The edge condition for the interval-first product. -/
theorem preservesMarksLeft (hp : IsCategoricalPattern S MS T K p) (f : Δ[1] ⊗ B ⟶ S)
    (hv : ∀ x : B _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const x) ≫ f ∈ MS) :
    ∀ e ∈ (sharp.obj Δ[1] ⊗ flat.obj B).marked, e ≫ f ∈ MS := by
  intro e he
  exact preservesMarks hp ((β_ B Δ[1]).hom ≫ f) hv
    (e ≫ (β_ Δ[1] B).hom) ⟨he.2, he.1⟩

/-- HA Lemma B.1.10 with the interval first and the vertex condition of the text. -/
theorem flatPrismLeft (hp : IsCategoricalPattern S MS T K p)
    (B₀ : B.Subcomplex) (f : Δ[1] ⊗ B ⟶ S)
    (hv : ∀ x : B _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const x) ≫ f ∈ MS)
    (ht : Triangles B₀ ((β_ B Δ[1]).hom ≫ f) T) :
    patternAnodyne MS T p (MarkedOver.cell
      ((sharp.obj Δ[1] ⊗ flat.obj B).comapHom (initialEndpoint.unionProd B₀).ι)
      f (preservesMarksLeft hp f hv)) :=
  swap (flat.obj B) B₀ f _ (flatPrism B₀ _ _ ht)

end HigherAlgebra.PatternPrism
