module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Extending inner fibrations from a subcomplex

Let `L` be a subcomplex of a quasicategory `S` and `p : C ⟶ L` an inner fibration. We give a
condition under which `p` is the restriction of a map from a quasicategory to `S`. The condition
uses a retraction of `S` onto a smaller subcomplex `F` of `L` and a lift of it to `C`. A simplex of
dimension `n` of the extension consists of a simplex `s` of `S`, a simplex of `C` over its
retraction, and a partial map from `Δ[n]` to `C` over `s` that is defined on the preimage of `L` and
that lifts the given simplex along the retraction of `C`. The partial maps are described by their
graphs, so that restriction along maps of simplices is strictly functorial.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {C S : SSet.{u}}

/-- The simplicial set of families of subcomplexes of `C`. -/
private def families (C : SSet.{u}) : SSet.{u} where
  obj n := (stdSimplex.obj n.unop ⊗ C).Subcomplex
  map f := ↾fun G ↦ G.preimage (stdSimplex.map f.unop ▷ C)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun G ↦ ?_
    change Subcomplex.preimage G (stdSimplex.map (𝟙 _) ▷ C) = G
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Subcomplex.preimage_id]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun G ↦ ?_
    change Subcomplex.preimage G (stdSimplex.map (g.unop ≫ f.unop) ▷ C) = _
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight, Subcomplex.preimage_comp]
    rfl

/-- A map `s : T ⟶ S`, a map `t : T ⟶ C` over `s ≫ r`, and the graph `G` of a partial map from `T`
to `C` over `s`, defined on the preimage of `L`, whose composite with `R` is `t`. -/
private structure IsPartialLift (L : S.Subcomplex) (q : C ⟶ S) (r : S ⟶ S) (R : C ⟶ C)
    {T : SSet.{u}} (s : T ⟶ S) (t : T ⟶ C) (G : (T ⊗ C).Subcomplex) : Prop where
  comp_eq : t ≫ q = s ≫ r
  over {n : SimplexCategoryᵒᵖ} {x : T.obj n} {c : C.obj n} (h : (x, c) ∈ G.obj n) :
    q.app n c = s.app n x
  retract {n : SimplexCategoryᵒᵖ} {x : T.obj n} {c : C.obj n} (h : (x, c) ∈ G.obj n) :
    R.app n c = t.app n x
  exists_mem {n : SimplexCategoryᵒᵖ} (x : T.obj n) (h : s.app n x ∈ L.obj n) :
    ∃ c, (x, c) ∈ G.obj n
  eq {n : SimplexCategoryᵒᵖ} {x : T.obj n} {c d : C.obj n} (h : (x, c) ∈ G.obj n)
    (h' : (x, d) ∈ G.obj n) : c = d

section

variable {L : S.Subcomplex} {q : C ⟶ S} {r : S ⟶ S} {R : C ⟶ C} {T : SSet.{u}}

/-- The restriction of a partial lift. -/
private theorem IsPartialLift.comp {T' : SSet.{u}} {s : T ⟶ S} {t : T ⟶ C}
    {G : (T ⊗ C).Subcomplex} (h : IsPartialLift L q r R s t G) (f : T' ⟶ T) :
    IsPartialLift L q r R (f ≫ s) (f ≫ t) (G.preimage (f ▷ C)) where
  comp_eq := by rw [Category.assoc, h.comp_eq, Category.assoc]
  over hx := h.over hx
  retract hx := h.retract hx
  exists_mem x hx := h.exists_mem (f.app _ x) hx
  eq hx hx' := h.eq hx hx'

/-- The graph of a map. -/
private def graph (f : T ⟶ C) : (T ⊗ C).Subcomplex where
  obj n := {x | x.2 = f.app n x.1}
  map {n m} g := by
    rintro ⟨x, c⟩ h
    exact (congrArg (C.map g) h).trans (NatTrans.naturality_apply f g x).symm

private theorem mem_graph {f : T ⟶ C} {n : SimplexCategoryᵒᵖ} {x : T.obj n} {c : C.obj n} :
    (x, c) ∈ (graph f).obj n ↔ c = f.app n x := Iff.rfl

/-- A map to `C` gives a partial lift that is defined everywhere. -/
private theorem isPartialLift_graph (hR : R ≫ q = q ≫ r) (f : T ⟶ C) :
    IsPartialLift L q r R (f ≫ q) (f ≫ R) (graph f) where
  comp_eq := by rw [Category.assoc, hR, Category.assoc]
  over h := by rw [mem_graph.1 h]; rfl
  retract h := by rw [mem_graph.1 h]; rfl
  exists_mem x _ := ⟨f.app _ x, rfl⟩
  eq h h' := (mem_graph.1 h).trans (mem_graph.1 h').symm

/-- A partial lift that is defined everywhere is the graph of a map. -/
private theorem IsPartialLift.exists_eq_graph {s : T ⟶ S} {t : T ⟶ C} {G : (T ⊗ C).Subcomplex}
    (h : IsPartialLift L q r R s t G) (hs : ∀ n x, s.app n x ∈ L.obj n) :
    ∃ f : T ⟶ C, G = graph f ∧ f ≫ q = s ∧ f ≫ R = t := by
  choose f hf using fun n x ↦ h.exists_mem x (hs n x)
  refine ⟨⟨fun n ↦ ↾(f n), fun n m g ↦ ?_⟩, ?_, ?_, ?_⟩
  · ext x
    exact h.eq (hf m _) (G.map g (hf n x))
  · ext n ⟨x, c⟩
    exact ⟨fun hc ↦ h.eq hc (hf n x), fun hc ↦ by rw [mem_graph.1 hc]; exact hf n x⟩
  · ext n x
    exact h.over (hf n x)
  · ext n x
    exact h.retract (hf n x)

variable (L q r R) in
/-- The simplicial set of partial lifts over the simplices of `S`. -/
private def extension : (S ⊗ C ⊗ families C).Subcomplex where
  obj n := {x | IsPartialLift L q r R (T := stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x.1)
    (SSet.yonedaEquiv.symm x.2.1) x.2.2}
  map {n m} f := by
    rintro ⟨s, t, G⟩ h
    have := IsPartialLift.comp h (stdSimplex.map f.unop)
    rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left] at this
    exact this

/-- The graph of the partial lift that belongs to a simplex of `T`. -/
private def graphAt (g : T ⟶ (extension L q r R : SSet.{u})) {n : SimplexCategoryᵒᵖ}
    (x : T.obj n) : (stdSimplex.obj n.unop ⊗ C).Subcomplex := (g.app n x).val.2.2

private theorem graphAt_map (g : T ⟶ (extension L q r R : SSet.{u})) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (x : T.obj n) :
    graphAt g (T.map f x) = (graphAt g x).preimage (stdSimplex.map f.unop ▷ C) := by
  rw [graphAt, NatTrans.naturality_apply]
  rfl

/-- The graph over `T` of a map to the simplicial set of partial lifts. -/
private def totalGraph (g : T ⟶ (extension L q r R : SSet.{u})) : (T ⊗ C).Subcomplex where
  obj n := {x | (stdSimplex.objEquiv.symm (𝟙 n.unop), x.2) ∈ (graphAt g x.1).obj n}
  map {n m} f := by
    rintro ⟨x, c⟩ h
    change _ ∈ (graphAt g (T.map f x)).obj m
    rw [graphAt_map]
    exact (graphAt g x).map f h

private theorem yonedaEquiv_symm_app_id {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) :
    (SSet.yonedaEquiv.symm x : stdSimplex.obj n ⟶ X).app _ (stdSimplex.objEquiv.symm (𝟙 n)) =
      x := by
  change X.map (𝟙 _) x = x
  rw [X.map_id]
  rfl

/-- The graph over `T` contains the graphs over the simplices of `T`. -/
private theorem mem_totalGraph (g : T ⟶ (extension L q r R : SSet.{u})) {n m : SimplexCategoryᵒᵖ}
    (x : T.obj n) (f : (stdSimplex.obj n.unop : SSet.{u}).obj m) (c : C.obj m) :
    ((SSet.yonedaEquiv.symm x : stdSimplex.obj n.unop ⟶ T).app m f, c) ∈ (totalGraph g).obj m ↔
      (f, c) ∈ (graphAt g x).obj m := by
  change _ ∈ (graphAt g (T.map (stdSimplex.objEquiv f).op x)).obj m ↔ _
  rw [graphAt_map]
  change (stdSimplex.objEquiv.symm (𝟙 m.unop ≫ stdSimplex.objEquiv f), c) ∈
    (graphAt g x).obj m ↔ _
  rw [Category.id_comp, Equiv.symm_apply_apply]

/-- A map to the simplicial set of partial lifts gives a partial lift. -/
private theorem isPartialLift_totalGraph (g : T ⟶ (extension L q r R : SSet.{u})) :
    IsPartialLift L q r R (g ≫ (extension L q r R).ι ≫ fst _ _)
      (g ≫ (extension L q r R).ι ≫ snd _ _ ≫ fst _ _) (totalGraph g) where
  comp_eq := by
    ext n x
    have := congr($((g.app n x).property.comp_eq).app _ (stdSimplex.objEquiv.symm (𝟙 n.unop)))
    exact (congrArg (q.app n) (yonedaEquiv_symm_app_id _)).symm.trans
      (this.trans (congrArg (r.app n) (yonedaEquiv_symm_app_id _)))
  over {n x c} h := (IsPartialLift.over (g.app n x).property h).trans (yonedaEquiv_symm_app_id _)
  retract {n x c} h :=
    (IsPartialLift.retract (g.app n x).property h).trans (yonedaEquiv_symm_app_id _)
  exists_mem {n} x h := (g.app n x).property.exists_mem _ (by rwa [yonedaEquiv_symm_app_id])
  eq {n x c d} h h' := IsPartialLift.eq (g.app n x).property h h'

private theorem extension_hom_ext {g g' : T ⟶ (extension L q r R : SSet.{u})}
    (h₁ : g ≫ (extension L q r R).ι ≫ fst _ _ = g' ≫ (extension L q r R).ι ≫ fst _ _)
    (h₂ : g ≫ (extension L q r R).ι ≫ snd _ _ ≫ fst _ _ =
      g' ≫ (extension L q r R).ι ≫ snd _ _ ≫ fst _ _)
    (h₃ : totalGraph g = totalGraph g') : g = g' := by
  ext n x
  refine Subtype.ext (Prod.ext congr($(h₁).app n x) (Prod.ext congr($(h₂).app n x) ?_))
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun ⟨f, c⟩ ↦ ?_)
  exact (mem_totalGraph g x f c).symm.trans (h₃ ▸ mem_totalGraph g' x f c)

/-- The map to the simplicial set of partial lifts given by a partial lift. -/
private def IsPartialLift.toExtension {s : T ⟶ S} {t : T ⟶ C} {G : (T ⊗ C).Subcomplex}
    (h : IsPartialLift L q r R s t G) : T ⟶ (extension L q r R : SSet.{u}) where
  app n := ↾fun x ↦ ⟨(s.app n x, t.app n x, G.preimage (SSet.yonedaEquiv.symm x ▷ C)), by
    have := h.comp (SSet.yonedaEquiv.symm x)
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp] at this
    exact this⟩
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact NatTrans.naturality_apply s f x
    · exact NatTrans.naturality_apply t f x
    change G.preimage (SSet.yonedaEquiv.symm (T.map f x) ▷ C) = (G.preimage _).preimage _
    rw [← Subcomplex.preimage_comp, ← comp_whiskerRight]
    exact congrArg (fun y ↦ G.preimage (y ▷ C)) (SSet.yonedaEquiv_symm_naturality_left _ _).symm

private theorem IsPartialLift.totalGraph_toExtension {s : T ⟶ S} {t : T ⟶ C}
    {G : (T ⊗ C).Subcomplex} (h : IsPartialLift L q r R s t G) :
    totalGraph h.toExtension = G := by
  ext n ⟨x, c⟩
  change ((SSet.yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 n.unop)), c) ∈ G.obj n ↔ _
  rw [yonedaEquiv_symm_app_id]
  rfl

private theorem totalGraph_comp {T' : SSet.{u}} (f : T' ⟶ T)
    (g : T ⟶ (extension L q r R : SSet.{u})) :
    totalGraph (f ≫ g) = (totalGraph g).preimage (f ▷ C) := rfl

variable (L) in
/-- The inclusion of `C` in the simplicial set of partial lifts. -/
private def inclusion (hR : R ≫ q = q ≫ r) : C ⟶ (extension L q r R : SSet.{u}) :=
  (isPartialLift_graph (L := L) hR (𝟙 C)).toExtension

/-- A map to the partial lifts factors through `C` if its graph is the graph of a map. -/
private theorem comp_inclusion_eq_iff (hR : R ≫ q = q ≫ r) (f : T ⟶ C)
    (g : T ⟶ (extension L q r R : SSet.{u})) :
    f ≫ inclusion L hR = g ↔ totalGraph g = graph f := by
  have h : totalGraph (f ≫ inclusion L hR) = graph f := by
    rw [totalGraph_comp, inclusion, IsPartialLift.totalGraph_toExtension]
    rfl
  refine ⟨by rintro rfl; exact h, fun h' ↦ ?_⟩
  have hg := isPartialLift_totalGraph g
  rw [h'] at hg
  refine extension_hom_ext ?_ ?_ (h.trans h'.symm)
  · ext n x
    exact hg.over (show (x, f.app n x) ∈ (graph f).obj n from rfl)
  · ext n x
    exact hg.retract (show (x, f.app n x) ∈ (graph f).obj n from rfl)

private theorem graph_injective {f g : T ⟶ C} (h : graph f = graph g) : f = g := by
  ext n x
  have : (x, f.app n x) ∈ (graph f).obj n := rfl
  rw [h] at this
  exact this

private theorem isPullback_inclusion {p : C ⟶ (L : SSet.{u})}
    (hR : R ≫ p ≫ L.ι = (p ≫ L.ι) ≫ r) :
    IsPullback (inclusion L hR) p ((extension L (p ≫ L.ι) r R).ι ≫ fst _ _) L.ι := by
  have hw : inclusion L hR ≫ (extension L (p ≫ L.ι) r R).ι ≫ fst _ _ = p ≫ L.ι := by
    ext n x
    rfl
  have key (c : PullbackCone ((extension L (p ≫ L.ι) r R).ι ≫ fst _ _) L.ι) :
      ∃ f : c.pt ⟶ C, totalGraph c.fst = graph f ∧ f ≫ p = c.snd := by
    obtain ⟨f, hf, hf', -⟩ := (isPartialLift_totalGraph c.fst).exists_eq_graph fun n x ↦ by
      rw [c.condition]
      exact (c.snd.app n x).property
    refine ⟨f, hf, ?_⟩
    rw [← cancel_mono L.ι, Category.assoc, hf', c.condition]
  choose f hf hfp using key
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw f (fun c ↦ (comp_inclusion_eq_iff hR _ _).2 (hf c)) hfp
    fun c m hm _ ↦ graph_injective (((comp_inclusion_eq_iff hR _ _).1 hm).symm.trans (hf c))⟩⟩

/-- The inner horn extensions in the simplicial set of partial lifts. -/
private theorem quasicategory_extension [S.Quasicategory] {p : C ⟶ (L : SSet.{u})}
    [InnerFibration p] (hR : R ≫ p ≫ L.ι = (p ≫ L.ι) ≫ r) (F : S.Subcomplex) (hF : F ≤ L)
    (hr : Subcomplex.range r ≤ F) (hr' : ∀ n, ∀ x ∈ F.obj n, r.app n x = x)
    (hR' : ∀ n (c : C.obj n), (p.app n c).val ∈ F.obj n → R.app n c = c)
    (hS : ∀ (n : ℕ) (i : Fin (n + 3)) (s : Δ[n + 2] ⟶ S), 0 < i → i < Fin.last (n + 2) →
      SSet.yonedaEquiv s ∉ L.obj (op ⦋n + 2⦌) → ∀ (m) (x : (Δ[n + 2] : SSet.{u}).obj m),
        s.app m x ∈ L.obj m → s.app m x ∈ F.obj m ∨ x ∈ (horn (n + 2) i).obj m) :
    (extension L (p ≫ L.ι) r R : SSet.{u}).Quasicategory := by
  refine ⟨fun n i g h₀ hn ↦ ?_⟩
  have hg := isPartialLift_totalGraph g
  obtain ⟨s', hs'⟩ := Quasicategory.hornFilling h₀ hn (g ≫ (extension L (p ≫ L.ι) r R).ι ≫ fst _ _)
  set t := g ≫ (extension L (p ≫ L.ι) r R).ι ≫ snd _ _ ≫ fst _ _ with ht
  have hp {a : (horn (n + 2) i : SSet.{u}) ⟶ C} {b : Δ[n + 2] ⟶ (L : SSet.{u})}
      (h : a ≫ p = (horn (n + 2) i).ι ≫ b) :
      ∃ c : Δ[n + 2] ⟶ C, (horn (n + 2) i).ι ≫ c = a ∧ c ≫ p = b := by
    obtain ⟨⟨l⟩⟩ := (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h₀ hn)).sq_hasLift
      ⟨h⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  suffices h : ∃ (t' : Δ[n + 2] ⟶ C) (G : (Δ[n + 2] ⊗ C).Subcomplex)
      (_ : IsPartialLift L (p ≫ L.ι) r R s' t' G), (horn (n + 2) i).ι ≫ t' = t ∧
        G.preimage ((horn (n + 2) i).ι ▷ C) = totalGraph g by
    obtain ⟨t', G, hG, h₁, h₂⟩ := h
    refine ⟨hG.toExtension, extension_hom_ext hs' h₁.symm ?_⟩
    rw [totalGraph_comp, hG.totalGraph_toExtension, h₂]
  by_cases hs : SSet.yonedaEquiv s' ∈ L.obj (op ⦋n + 2⦌)
  · have hs₂ (m) (x : (Δ[n + 2] : SSet.{u}).obj m) : s'.app m x ∈ L.obj m := by
      have := L.map (stdSimplex.objEquiv x).op hs
      rw [← SSet.yonedaEquiv.symm_apply_apply s']
      exact this
    obtain ⟨f, hf, hfq, hfR⟩ := hg.exists_eq_graph fun m x ↦ by
      rw [hs']
      exact hs₂ m _
    have hs₃ : Subcomplex.range s' ≤ L := by
      rintro m _ ⟨x, rfl⟩
      exact hs₂ m x
    obtain ⟨c, hc, hcp⟩ := hp (b := L.lift s' hs₃) (a := f) (by
      rw [← cancel_mono L.ι, Category.assoc, hfq, hs', Category.assoc, Subcomplex.lift_ι])
    have hcs : c ≫ p ≫ L.ι = s' := by rw [reassoc_of% hcp, Subcomplex.lift_ι]
    refine ⟨c ≫ R, graph c, hcs ▸ isPartialLift_graph hR c, ?_, ?_⟩
    · rw [reassoc_of% hc, hfR]
    · rw [hf, ← hc]
      rfl
  · have hs₃ : Subcomplex.range (s' ≫ r) ≤ L := by
      rintro m _ ⟨x, rfl⟩
      exact hF _ (hr _ ⟨_, rfl⟩)
    obtain ⟨t', ht', htp⟩ := hp (a := t) (b := L.lift (s' ≫ r) hs₃) (by
      rw [← cancel_mono L.ι, Category.assoc, hg.comp_eq, hs', Category.assoc, Category.assoc,
        Subcomplex.lift_ι])
    have htq : t' ≫ p ≫ L.ι = s' ≫ r := by rw [reassoc_of% htp, Subcomplex.lift_ι]
    have hF' {m} {x : (Δ[n + 2] : SSet.{u}).obj m} (hx : s'.app m x ∈ F.obj m) :
        (p.app m (t'.app m x)).val = s'.app m x := by
      have := congr($(htq).app m x)
      exact this.trans (hr' m _ hx)
    have hgF {m} {x : (Δ[n + 2] : SSet.{u}).obj m} (hx : s'.app m x ∈ F.obj m)
        (hx' : x ∈ (horn (n + 2) i).obj m) {c : C.obj m}
        (hc : ((⟨x, hx'⟩ : (horn (n + 2) i : SSet.{u}).obj m), c) ∈ (totalGraph g).obj m) :
        c = t'.app m x := by
      have h₁ : (p.app m c).val = s'.app m x := (hg.over hc).trans congr($(hs').app m ⟨x, hx'⟩)
      have h₂ := hg.retract hc
      rw [hR' m c (by rwa [h₁])] at h₂
      exact h₂.trans congr($(ht').app m ⟨x, hx'⟩).symm
    let G : (Δ[n + 2] ⊗ C : SSet.{u}).Subcomplex :=
      { obj m := {x | (∃ h : x.1 ∈ (horn (n + 2) i).obj m,
          ((⟨x.1, h⟩ : (horn (n + 2) i : SSet.{u}).obj m), x.2) ∈ (totalGraph g).obj m) ∨
            s'.app m x.1 ∈ F.obj m ∧ x.2 = t'.app m x.1}
        map {m k} f := by
          rintro ⟨x, c⟩ (⟨h, hx⟩ | ⟨h, hx⟩)
          · exact .inl ⟨(horn (n + 2) i).map f h, (totalGraph g).map f hx⟩
          · refine .inr ⟨?_, (congrArg (C.map f) hx).trans (NatTrans.naturality_apply t' f x).symm⟩
            change s'.app k ((Δ[n + 2] : SSet.{u}).map f x) ∈ F.obj k
            rw [NatTrans.naturality_apply]
            exact F.map f h }
    refine ⟨t', G, ⟨htq, ?_, ?_, ?_, ?_⟩, ht', ?_⟩
    · rintro m x c (⟨h, hx⟩ | ⟨h, hx⟩)
      · exact (hg.over hx).trans congr($(hs').app m ⟨x, h⟩)
      · exact (congrArg (fun c ↦ (p.app m c).val) hx).trans (hF' h)
    · rintro m x c (⟨h, hx⟩ | ⟨h, hx⟩)
      · exact (hg.retract hx).trans congr($(ht').app m ⟨x, h⟩).symm
      · refine (hR' m c ?_).trans hx
        rw [show c = _ from hx]
        rwa [hF' h]
    · intro m x hx
      obtain h | h := hS n i s' h₀ hn hs m x hx
      · exact ⟨t'.app m x, .inr ⟨h, rfl⟩⟩
      · obtain ⟨c, hc⟩ := hg.exists_mem ⟨x, h⟩ (by rw [hs']; exact hx)
        exact ⟨c, .inl ⟨h, hc⟩⟩
    · rintro m x c d (⟨h, hx⟩ | ⟨h, hx⟩) (⟨h', hx'⟩ | ⟨h', hx'⟩)
      · exact hg.eq hx hx'
      · exact (hgF h' h hx).trans hx'.symm
      · exact hx.trans (hgF h h' hx').symm
      · exact hx.trans hx'.symm
    · ext m ⟨⟨x, hx⟩, c⟩
      refine ⟨?_, fun h ↦ .inl ⟨hx, h⟩⟩
      rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact h'
      · obtain ⟨d, hd⟩ := hg.exists_mem ⟨x, hx⟩ (by rw [hs']; exact hF _ h)
        have : c = d := h'.trans (hgF h hx hd).symm
        rwa [this]

end

/-- Let `r : S ⟶ S` be a retraction onto `F ≤ L`, and let `R : C ⟶ C` lie over `r` and fix the
simplices over `F`. If a simplex `s` outside `L` has all its faces in `L` in `F` or in the horn,
for each inner horn, then the inner fibration `p : C ⟶ L` is the pullback of a map from a
quasicategory to `S`. -/
theorem exists_isPullback_quasicategory [S.Quasicategory] {L : S.Subcomplex}
    (p : C ⟶ (L : SSet.{u})) [InnerFibration p] {r : S ⟶ S} {R : C ⟶ C}
    (hR : R ≫ p ≫ L.ι = (p ≫ L.ι) ≫ r) (F : S.Subcomplex) (hF : F ≤ L)
    (hr : Subcomplex.range r ≤ F) (hr' : ∀ n, ∀ x ∈ F.obj n, r.app n x = x)
    (hR' : ∀ n (c : C.obj n), (p.app n c).val ∈ F.obj n → R.app n c = c)
    (hS : ∀ (n : ℕ) (i : Fin (n + 3)) (s : Δ[n + 2] ⟶ S), 0 < i → i < Fin.last (n + 2) →
      SSet.yonedaEquiv s ∉ L.obj (op ⦋n + 2⦌) → ∀ (m) (x : (Δ[n + 2] : SSet.{u}).obj m),
        s.app m x ∈ L.obj m → s.app m x ∈ F.obj m ∨ x ∈ (horn (n + 2) i).obj m) :
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (i : C ⟶ C') (p' : C' ⟶ S), IsPullback i p p' L.ι :=
  ⟨_, quasicategory_extension hR F hF hr hr' hR' hS, _, _, isPullback_inclusion hR⟩

end HigherAlgebra.Fibrations
