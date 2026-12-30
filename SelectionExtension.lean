import Mathlib

/-!
# Extending continuous selections from finite sets to compact and closed sets

For a Hausdorff space `X` consider the families of its nonempty finite, compact and closed subsets
with the Vietoris topology. A continuous selection for such a family `D` is a continuous map
`g : D → X` with `g S ∈ S` for every `S`. V. Gutev (*Extension of hyperspace selections*,
arXiv:2310.19085v2, Section 5) studies the following properties of `X`.

* (5.1) The finite sets have a continuous selection, and each one extends to the compact sets.
  This is `SelectionsExtend (finiteSets X) (compactFamily X)`.
* (5.3) The finite sets have a continuous selection, and each one extends to the closed sets.
  This is `SelectionsExtend (finiteSets X) (closedFamily X)`.

Main results, for Hausdorff `X`:

* `selectionsExtend_compact_iff`: (5.1) holds if and only if the finite sets have a continuous
  selection and every compact set meets only finitely many components of `X`.
* `selectionsExtend_closed_iff`: (5.3) holds if and only if the finite sets have a continuous
  selection, `X` is compact, and `X` has only finitely many components.
* `question_36`, ..., `question_42`: positive answers to Questions 36-42 of Gutev's paper.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used.
-/

/-! ## Definitions

The next four definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-- The nonempty compact subsets of `X`. -/
def compactFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsCompact s}

/-- The nonempty finite subsets of `X`. -/
def finiteSets (X : Type*) : Set (Set X) :=
  {s | s.Nonempty ∧ s.Finite}

/-- `D` has a continuous selection, and every continuous selection for `D` extends to a continuous
selection for `E`. -/
def SelectionsExtend {X : Type*} [TopologicalSpace X] (D E : Set (Set X)) : Prop :=
  HasSelection D ∧ ∀ g, IsSelection D g → ∃ f, IsSelection E f ∧ EqOn f g D

/-- `X` is scattered: every nonempty subset has a relatively isolated point. -/
def IsScattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ p, ∃ V : Set X, IsOpen V ∧ V ∩ S = {p}

/-- A zero-selection chooses from every nonempty closed set a point which is isolated in it. -/
def IsZeroSelection {X : Type*} [TopologicalSpace X] (f : Set X → X) : Prop :=
  ∀ S ∈ closedFamily X, ∃ V : Set X, IsOpen V ∧ V ∩ S = {f S}

/-- The quasi-component of `x`: all points which lie in every clopen set that contains `x`. -/
def quasiComponent {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∀ s : Set X, IsClopen s → x ∈ s → y ∈ s}

/-! ## Compact sets meet finitely many quasi-components (Section 2 of the written proof) -/

namespace SelectionExtension

section
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

theorem continuous_inter_clopen {V : Set X} (hV : IsClopen V) :
    Continuous (fun S : Set X => S ∩ V) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  constructor
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isOpen.union hW).powerset_vietoris
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isClosed.union hW).powerset_vietoris

/-- The sets which lie in `U 0 ∪ … ∪ U n` and meet each of `U 0, …, U n`. -/
def block (U : ℕ → Set X) (n : ℕ) : Set (Set X) :=
  {S | S ⊆ ⋃ k ∈ Iic n, U k} ∩ ⋂ k ∈ Iic n, {S | (S ∩ U k).Nonempty}

theorem isOpen_block {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (n : ℕ) : IsOpen (block U n) := by
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_biUnion fun k _ => hU k).powerset_vietoris
  · exact (finite_Iic n).isOpen_biInter fun k _ =>
      TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hU k)

omit [TopologicalSpace X] in
theorem block_meets {U : ℕ → Set X} {n k : ℕ} {S : Set X} (hS : S ∈ block U n) (hk : k ≤ n) :
    (S ∩ U k).Nonempty :=
  mem_iInter₂.1 hS.2 k hk

omit [TopologicalSpace X] in
theorem block_unique {U : ℕ → Set X} (hd : Pairwise (Function.onFun Disjoint U)) {m n : ℕ}
    {S : Set X} (hm : S ∈ block U m) (hn : S ∈ block U n) : m = n := by
  have key : ∀ {m n : ℕ}, S ∈ block U m → S ∈ block U n → ¬ m < n := by
    intro m n hm hn hlt
    obtain ⟨y, hyS, hyn⟩ := block_meets hn le_rfl
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hm.1 hyS)
    have hkm : k ≤ m := hk
    exact disjoint_left.1 (hd (by omega : k ≠ n)) hyk hyn
  exact le_antisymm (not_lt.1 (key hn hm)) (not_lt.1 (key hm hn))

/-- A set which misses some `U m` and lies in no block has a neighbourhood which misses all
blocks. -/
theorem exists_open_disjoint_blocks {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) {S : Set X}
    (hS : S.Nonempty) (hm : ∃ m, ¬ (S ∩ U m).Nonempty) (h : ∀ n, S ∉ block U n) :
    ∃ N : Set (Set X), IsOpen N ∧ S ∈ N ∧ ∀ T ∈ N, ∀ n, T ∉ block U n := by
  classical
  obtain ⟨m, hmS, hmin⟩ : ∃ m, ¬ (S ∩ U m).Nonempty ∧ ∀ k < m, (S ∩ U k).Nonempty :=
    ⟨Nat.find hm, Nat.find_spec hm, fun k hk => not_not.1 (Nat.find_min hm hk)⟩
  have hW : IsClosed (⋃ k ∈ Iio m, U k) := (finite_Iio m).isClosed_biUnion fun k _ => (hU k).1
  refine ⟨(U m)ᶜ.powerset ∩ {T | (T ∩ (⋃ k ∈ Iio m, U k)ᶜ).Nonempty}, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact ((hU m).compl.isOpen.powerset_vietoris).inter
      (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hW.isOpen_compl)
  · intro y hy hym
    exact hmS ⟨y, hy, hym⟩
  · by_contra hcon
    have hsub : S ⊆ ⋃ k ∈ Iio m, U k := by
      intro y hy
      by_contra hy'
      exact hcon ⟨y, hy, hy'⟩
    rcases m with _ | j
    · obtain ⟨y, hy⟩ := hS
      obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 (hsub hy)
      exact absurd hk (Nat.not_lt_zero k)
    · refine h j ⟨fun y hy => ?_, mem_iInter₂.2 fun k hk => hmin k (Nat.lt_succ_of_le hk)⟩
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hsub hy)
      exact mem_iUnion₂.2 ⟨k, Nat.lt_succ_iff.1 hk, hyk⟩
  · rintro T ⟨hT1, y, hyT, hy⟩ n hTn
    rcases le_or_gt m n with hmn | hmn
    · obtain ⟨z, hzT, hz⟩ := block_meets hTn hmn
      exact hT1 hzT hz
    · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hTn.1 hyT)
      exact hy (mem_iUnion₂.2 ⟨k, lt_of_le_of_lt hk hmn, hyk⟩)

omit [TopologicalSpace X] in
/-- A finite set misses some member of a disjoint sequence. -/
theorem exists_not_meets {U : ℕ → Set X} (hd : Pairwise (Function.onFun Disjoint U)) {S : Set X}
    (hS : S.Finite) : ∃ m, ¬ (S ∩ U m).Nonempty := by
  by_contra hcon
  push Not at hcon
  choose y hy using hcon
  refine Set.infinite_of_injective_forall_mem (f := y) ?_ (fun n => (hy n).1) hS
  intro m n hmn
  by_contra hne
  exact disjoint_left.1 (hd hne) (hy m).2 (hmn ▸ (hy n).2)

open Classical in
/-- **Lemma 1.** Given a continuous selection for the finite sets, a disjoint sequence of clopen
sets `U n` and numbers `c n ≤ n`, there is a continuous selection for the finite sets which chooses
from `S ∩ U (c n)` whenever `S` lies in the `n`-th block. -/
theorem exists_modified_selection {σ : Set X → X} (hσ : IsSelection (finiteSets X) σ)
    {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n)) (hd : Pairwise (Function.onFun Disjoint U))
    {c : ℕ → ℕ} (hc : ∀ n, c n ≤ n) :
    ∃ g, IsSelection (finiteSets X) g ∧ ∀ n, ∀ S ∈ block U n, S.Finite → g S ∈ S ∩ U (c n) := by
  let g : Set X → X := fun S =>
    if h : ∃ n, S ∈ block U n then σ (S ∩ U (c h.choose)) else σ S
  have hg₁ : ∀ n, ∀ S ∈ block U n, g S = σ (S ∩ U (c n)) := by
    intro n S hS
    have h : ∃ n, S ∈ block U n := ⟨n, hS⟩
    have h1 : g S = σ (S ∩ U (c h.choose)) := dite_eq_left h
    rw [h1, block_unique hd h.choose_spec hS]
  have hg₂ : ∀ S, (∀ n, S ∉ block U n) → g S = σ S := by
    intro S hS
    exact dite_eq_right (fun h => hS _ h.choose_spec)
  have hmem : ∀ n, ∀ S ∈ finiteSets X ∩ block U n, S ∩ U (c n) ∈ finiteSets X := fun n S hS =>
    ⟨block_meets hS.2 (hc n), hS.1.2.subset inter_subset_left⟩
  have hgmem : ∀ n, ∀ S ∈ block U n, S.Finite → g S ∈ S ∩ U (c n) := by
    intro n S hS hfin
    rw [hg₁ n S hS]
    exact hσ.2 _ (hmem n S ⟨⟨(block_meets hS (hc n)).mono inter_subset_left, hfin⟩, hS⟩)
  refine ⟨g, ⟨?_, ?_⟩, hgmem⟩
  · intro S hS
    by_cases h : ∃ n, S ∈ block U n
    · obtain ⟨n, hn⟩ := h
      have h1 : ContinuousWithinAt (fun T => σ (T ∩ U (c n))) (finiteSets X ∩ block U n) S :=
        ContinuousWithinAt.comp (t := finiteSets X) (hσ.1 _ (hmem n S ⟨hS, hn⟩))
          (continuous_inter_clopen (hU (c n))).continuousWithinAt (hmem n)
      have h2 : ContinuousWithinAt g (finiteSets X ∩ block U n) S :=
        h1.congr (fun T hT => hg₁ n T hT.2) (hg₁ n S hn)
      exact (continuousWithinAt_inter ((isOpen_block (fun k => (hU k).2) n).mem_nhds hn)).1 h2
    · have h' : ∀ n, S ∉ block U n := fun n hn => h ⟨n, hn⟩
      obtain ⟨N, hNo, hSN, hN⟩ := exists_open_disjoint_blocks hU hS.1 (exists_not_meets hd hS.2) h'
      have h1 : ContinuousWithinAt σ (finiteSets X ∩ N) S := (hσ.1 S hS).mono inter_subset_left
      have h2 : ContinuousWithinAt g (finiteSets X ∩ N) S :=
        h1.congr (fun T hT => hg₂ T (hN T hT.2)) (hg₂ S h')
      exact (continuousWithinAt_inter (hNo.mem_nhds hSN)).1 h2
  · intro S hS
    by_cases h : ∃ n, S ∈ block U n
    · obtain ⟨n, hn⟩ := h
      exact (hgmem n S hn hS.2).1
    · rw [hg₂ S (fun n hn => h ⟨n, hn⟩)]
      exact hσ.2 S hS

open Filter Topology in
/-- An increasing sequence of sets converges to the closure of its union. -/
theorem tendsto_closure_iUnion {F : ℕ → Set X} (hF : Monotone F) :
    Tendsto F atTop (𝓝 (closure (⋃ n, F n))) := by
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) hS
  · exact Eventually.of_forall fun n =>
      ((subset_iUnion F n).trans subset_closure).trans hS
  · obtain ⟨x, hx, hxU⟩ := hS
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨y, hF hm hn, hyU⟩

open Filter Topology in
/-- **Lemma 2.** If the continuous selections for the finite sets extend to a family `E` which
contains the finite sets, then `E` does not contain the closure of a sequence `x n ∈ U n`, where the
`U n` are disjoint clopen sets. -/
theorem closure_range_notMem [T2Space X] {E : Set (Set X)} (hE : finiteSets X ⊆ E)
    (h : SelectionsExtend (finiteSets X) E) {U : ℕ → Set X} (hU : ∀ n, IsClopen (U n))
    (hd : Pairwise (Function.onFun Disjoint U)) {x : ℕ → X} (hx : ∀ n, x n ∈ U n) :
    closure (range x) ∉ E := by
  intro hT
  obtain ⟨⟨σ, hσ⟩, hext⟩ := h
  -- choose from `U 0` in the even blocks and from `U n` in the odd blocks
  let c : ℕ → ℕ := fun n => if Even n then 0 else n
  have hc : ∀ n, c n ≤ n := fun n => by
    dsimp only [c]
    split_ifs
    · exact Nat.zero_le n
    · exact le_rfl
  obtain ⟨g, hg, hgc⟩ := exists_modified_selection hσ hU hd hc
  obtain ⟨f, hf, hfg⟩ := hext g hg
  let F : ℕ → Set X := fun n => x '' Iic n
  have hFmono : Monotone F := fun m n hmn => image_mono (Iic_subset_Iic.2 hmn)
  have hFfin : ∀ n, F n ∈ finiteSets X := fun n =>
    ⟨⟨x n, mem_image_of_mem x self_mem_Iic⟩, (finite_Iic n).image x⟩
  have hFblock : ∀ n, F n ∈ block U n := by
    intro n
    refine ⟨?_, mem_iInter₂.2 fun k hk => ⟨x k, mem_image_of_mem x hk, hx k⟩⟩
    rintro y ⟨k, hk, rfl⟩
    exact mem_iUnion₂.2 ⟨k, hk, hx k⟩
  have hval : ∀ n, f (F n) = x (c n) := by
    intro n
    rw [hfg (hFfin n)]
    obtain ⟨⟨k, hk, hkg⟩, hgU⟩ := hgc n _ (hFblock n) (hFfin n).2
    rw [← hkg] at hgU ⊢
    by_contra hne
    exact disjoint_left.1 (hd (fun h => hne (congrArg x h) : k ≠ c n)) (hx k) hgU
  have hunion : (⋃ n, F n) = range x := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, k, -, rfl⟩ := mem_iUnion.1 hy
      exact mem_range_self k
    · rintro ⟨n, rfl⟩
      exact mem_iUnion.2 ⟨n, mem_image_of_mem x self_mem_Iic⟩
  have hlim : Tendsto (fun n => f (F n)) atTop (𝓝 (f (closure (range x)))) := by
    have h1 : Tendsto F atTop (𝓝[E] (closure (range x))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hunion ▸ tendsto_closure_iUnion hFmono, Eventually.of_forall fun n => hE (hFfin n)⟩
    exact (hf.1 _ hT).tendsto.comp h1
  have heven : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  have hodd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have h0 : f (closure (range x)) = x 0 := by
    refine tendsto_nhds_unique (hlim.comp heven) ?_
    have : ((fun n => f (F n)) ∘ fun k => 2 * k) = fun _ => x 0 := by
      funext k
      have : c (2 * k) = 0 := ite_eq_left (even_two_mul k)
      simp only [Function.comp_apply, hval, this]
    rw [this]
    exact tendsto_const_nhds
  have h1 := hlim.comp hodd
  rw [h0] at h1
  obtain ⟨k, hk⟩ := (h1.eventually ((hU 0).2.mem_nhds (hx 0))).exists
  have hck : c (2 * k + 1) = 2 * k + 1 :=
    ite_eq_right (by simp)
  simp only [Function.comp_apply, hval, hck] at hk
  exact disjoint_left.1 (hd (by omega : 0 ≠ 2 * k + 1)) hk (hx _)

end

/-! ### Quasi-components -/

section
variable {X : Type*} [TopologicalSpace X]

theorem mem_quasiComponent_self (x : X) : x ∈ quasiComponent x := fun _ _ h => h

theorem quasiComponent_subset {x : X} {s : Set X} (hs : IsClopen s) (hx : x ∈ s) :
    quasiComponent x ⊆ s := fun _ hy => hy s hs hx

theorem quasiComponent_symm {x y : X} (h : y ∈ quasiComponent x) : x ∈ quasiComponent y := by
  intro s hs hy
  by_contra hx
  exact h sᶜ hs.compl hx hy

theorem quasiComponent_eq {x y : X} (h : y ∈ quasiComponent x) :
    quasiComponent y = quasiComponent x := by
  have key : ∀ {a b : X}, b ∈ quasiComponent a → quasiComponent b ⊆ quasiComponent a :=
    fun hab _ hz s hs ha => hz s hs (hab s hs ha)
  exact Subset.antisymm (key h) (key (quasiComponent_symm h))

theorem isClosed_quasiComponent (x : X) : IsClosed (quasiComponent x) := by
  have : quasiComponent x = ⋂ s ∈ {s : Set X | IsClopen s ∧ x ∈ s}, s := by
    ext y
    exact ⟨fun h => mem_iInter₂.2 fun s hs => h s hs.1 hs.2,
      fun h s hs hx => mem_iInter₂.1 h s ⟨hs, hx⟩⟩
  rw [this]
  exact isClosed_biInter fun s hs => hs.1.1

theorem exists_clopen_of_ne {x y : X} (h : quasiComponent x ≠ quasiComponent y) :
    ∃ s : Set X, IsClopen s ∧ x ∈ s ∧ y ∉ s := by
  by_contra hcon
  push Not at hcon
  exact h (quasiComponent_eq (y := y) (x := x) (fun s hs hx => hcon s hs hx)).symm

/-- A set which meets infinitely many quasi-components meets each member of some disjoint sequence
of clopen sets. -/
theorem exists_disjoint_clopens {K : Set X} (hK : (quasiComponent '' K).Infinite) :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ Pairwise (Function.onFun Disjoint U) ∧
      ∀ n, (K ∩ U n).Nonempty := by
  let P : Type _ := {A : Set X // IsClopen A ∧ (quasiComponent '' (K ∩ A)).Infinite}
  have step : ∀ p : P, ∃ q : P, q.1 ⊆ p.1 ∧ (K ∩ (p.1 \ q.1)).Nonempty := by
    rintro ⟨A, hA, hinf⟩
    obtain ⟨-, ⟨x, hx, rfl⟩, -, ⟨y, hy, rfl⟩, hne⟩ := hinf.nontrivial
    obtain ⟨s, hs, hxs, hys⟩ := exists_clopen_of_ne hne
    have hsplit : quasiComponent '' (K ∩ A) =
        quasiComponent '' (K ∩ (A ∩ s)) ∪ quasiComponent '' (K ∩ (A \ s)) := by
      rw [← image_union, ← inter_union_distrib_left, inter_union_sdiff]
    rw [hsplit, infinite_union] at hinf
    rcases hinf with h | h
    · exact ⟨⟨A ∩ s, hA.inter hs, h⟩, inter_subset_left, y, hy.1, hy.2, fun h => hys h.2⟩
    · exact ⟨⟨A \ s, hA.diff hs, h⟩, sdiff_subset, x, hx.1, hx.2, fun h => h.2 hxs⟩
  choose next hsub hmeet using step
  let A : ℕ → P := fun n => Nat.rec ⟨univ, isClopen_univ, by rwa [inter_univ]⟩ (fun _ p => next p) n
  have hanti : Antitone fun n => (A n).1 := antitone_nat_of_succ_le fun n => hsub (A n)
  refine ⟨fun n => (A n).1 \ (A (n + 1)).1, fun n => (A n).2.1.diff (A (n + 1)).2.1, ?_,
    fun n => hmeet (A n)⟩
  have key : ∀ {m n : ℕ}, m < n → Disjoint ((A m).1 \ (A (m + 1)).1) ((A n).1 \ (A (n + 1)).1) :=
    fun hmn => disjoint_left.2 fun y hy hy' => hy.2 (hanti hmn hy'.1)
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key h
  · exact (key h).symm

end

section
variable {X : Type*} [TopologicalSpace X]

/-- **Proposition 3**, compact sets. If every continuous selection for the finite sets extends to
the compact sets, then a compact set meets only finitely many quasi-components of `X`. -/
theorem finite_quasiComponents_of_isCompact [T2Space X]
    (h : SelectionsExtend (finiteSets X) (compactFamily X)) {K : Set X} (hK : IsCompact K) :
    (quasiComponent '' K).Finite := by
  by_contra hinf
  obtain ⟨U, hU, hd, hne⟩ := exists_disjoint_clopens hinf
  choose x hx using hne
  have hsub : closure (range x) ⊆ K :=
    closure_minimal (range_subset_iff.2 fun n => (hx n).1) hK.isClosed
  exact closure_range_notMem (E := compactFamily X) (fun S hS => ⟨hS.1, hS.2.isCompact⟩) h hU hd
    (fun n => (hx n).2)
    ⟨⟨x 0, subset_closure (mem_range_self 0)⟩, hK.of_isClosed_subset isClosed_closure hsub⟩

/-- **Proposition 3**, the whole space. If every continuous selection for the finite sets extends to
the closed sets, then `X` has only finitely many quasi-components. -/
theorem finite_quasiComponents [T2Space X]
    (h : SelectionsExtend (finiteSets X) (closedFamily X)) :
    (range (quasiComponent : X → Set X)).Finite := by
  by_contra hinf
  rw [← image_univ] at hinf
  obtain ⟨U, hU, hd, hne⟩ := exists_disjoint_clopens hinf
  choose x hx using hne
  exact closure_range_notMem (E := closedFamily X) (fun S hS => ⟨hS.1, hS.2.isClosed⟩) h hU hd
    (fun n => (hx n).2)
    ⟨⟨x 0, subset_closure (mem_range_self 0)⟩, isClosed_closure⟩

theorem quasiComponent_injective [TotallySeparatedSpace X] :
    Function.Injective (quasiComponent : X → Set X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨s, hs, hx, hy⟩ := exists_isClopen_of_totally_separated hne
  exact hy (quasiComponent_subset hs hx (hxy ▸ mem_quasiComponent_self y))

end

section
variable {X : Type*} [TopologicalSpace X]

/-! ## Weak selections and components (Section 3 of the written proof) -/

/-- An open relation which orders every pair of different points in exactly one way. -/
structure IsOpenTournament {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop where
  isOpen : IsOpen {p : X × X | r p.1 p.2}
  asymm : ∀ {x y}, r x y → ¬ r y x
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

namespace IsOpenTournament

variable {r : X → X → Prop}

theorem swap (hr : IsOpenTournament r) : IsOpenTournament (fun x y => r y x) where
  isOpen := hr.isOpen.preimage continuous_swap
  asymm := fun h h' => hr.asymm h h'
  total := fun h => (hr.total h).symm

theorem irrefl (hr : IsOpenTournament r) (x : X) : ¬ r x x := fun h => hr.asymm h h

theorem ne (hr : IsOpenTournament r) {x y : X} (h : r x y) : x ≠ y := by
  rintro rfl
  exact hr.irrefl x h

theorem isOpen_gt (hr : IsOpenTournament r) (a : X) : IsOpen {t | r a t} :=
  hr.isOpen.preimage (by fun_prop : Continuous fun t : X => (a, t))

theorem isOpen_lt (hr : IsOpenTournament r) (a : X) : IsOpen {t | r t a} :=
  hr.isOpen.preimage (by fun_prop : Continuous fun t : X => (t, a))

/-- (F1) A point outside a connected set lies before or after the whole set. -/
theorem all_or_all (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {x : X}
    (hx : x ∉ C) : (∀ t ∈ C, r x t) ∨ ∀ t ∈ C, r t x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s, hs, hxs⟩, t, ht, htx⟩ := hcon
  have hne : ∀ t ∈ C, x ≠ t := fun t ht h => hx (h ▸ ht)
  obtain ⟨y, hy, h1, h2⟩ := hC _ _ (hr.isOpen_gt x) (hr.isOpen_lt x)
    (fun t ht => hr.total (hne t ht))
    ⟨t, ht, (hr.total (hne t ht)).resolve_right htx⟩
    ⟨s, hs, (hr.total (hne s hs)).resolve_left hxs⟩
  exact hr.asymm h1 h2

/-- (F2) The relation is transitive on a connected set. -/
theorem trans (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {a b c : X}
    (ha : a ∈ C) (hb : b ∈ C) (hab : r a b) (hbc : r b c) : r a c := by
  by_contra hac
  have hca : r c a := by
    refine (hr.total ?_).resolve_left hac
    rintro rfl
    exact hr.asymm hab hbc
  have hcov : C ⊆ {t | r c t ∧ r t b} ∪ {t | r t c ∨ r b t} := by
    intro t _
    by_cases h1 : r t c
    · exact Or.inr (Or.inl h1)
    by_cases h2 : r b t
    · exact Or.inr (Or.inr h2)
    have htc : t ≠ c := by rintro rfl; exact h2 hbc
    have htb : t ≠ b := by rintro rfl; exact h1 hbc
    exact Or.inl ⟨(hr.total htc).resolve_left h1, (hr.total htb).resolve_right h2⟩
  obtain ⟨t, -, ⟨h1, h2⟩, h3⟩ := hC _ _ ((hr.isOpen_gt c).inter (hr.isOpen_lt b))
    ((hr.isOpen_lt c).union (hr.isOpen_gt b)) hcov ⟨a, ha, hca, hab⟩ ⟨b, hb, Or.inl hbc⟩
  rcases h3 with h3 | h3
  · exact hr.asymm h1 h3
  · exact hr.asymm h2 h3

end IsOpenTournament

/-- If `C` is connected and `C \ {c}` is covered by two open sets which are disjoint on `C`, then
each of them has a connected union with `c`. -/
theorem isPreconnected_insert_inter {C u v : Set X} (hC : IsPreconnected C) {c : X} (hc : c ∈ C)
    (hu : IsOpen u) (hv : IsOpen v) (hcov : ∀ t ∈ C, t ≠ c → t ∈ u ∨ t ∈ v)
    (hd : ∀ t ∈ C, t ∈ u → t ∉ v) : IsPreconnected (insert c (C ∩ u)) := by
  have key : ∀ P Q : Set X, IsOpen P → IsOpen Q → insert c (C ∩ u) ⊆ P ∪ Q → c ∈ P →
      (insert c (C ∩ u) ∩ Q).Nonempty → (insert c (C ∩ u) ∩ (P ∩ Q)).Nonempty := by
    rintro P Q hP hQ hPQ hcP ⟨q, hqA, hqQ⟩
    rcases hqA with rfl | hqA
    · exact ⟨q, mem_insert _ _, hcP, hqQ⟩
    have hcov' : C ⊆ (P ∪ v) ∪ (Q ∩ u) := by
      intro t ht
      by_cases htc : t = c
      · exact Or.inl (Or.inl (htc ▸ hcP))
      rcases hcov t ht htc with h | h
      · rcases hPQ (mem_insert_of_mem c ⟨ht, h⟩) with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr ⟨h', h⟩
      · exact Or.inl (Or.inr h)
    obtain ⟨t, ht, h1, h2⟩ := hC _ _ (hP.union hv) (hQ.inter hu) hcov'
      ⟨c, hc, Or.inl hcP⟩ ⟨q, hqA.1, hqQ, hqA.2⟩
    rcases h1 with h1 | h1
    · exact ⟨t, mem_insert_of_mem c ⟨ht, h2.2⟩, h1, h2.1⟩
    · exact absurd h1 (hd t ht h2.2)
  intro P Q hP hQ hPQ hneP hneQ
  rcases hPQ (mem_insert c _) with h | h
  · exact key P Q hP hQ hPQ h hneQ
  · rw [inter_comm P Q]
    exact key Q P hQ hP (by rwa [union_comm]) h hneP

namespace IsOpenTournament

variable {r : X → X → Prop}

/-- (F3), first part: the part of a connected set after one of its points is connected. -/
theorem isPreconnected_gt (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {c : X}
    (hc : c ∈ C) : IsPreconnected {t | t ∈ C ∧ r c t} := by
  rintro u v hu hv huv ⟨a, ⟨haC, hca⟩, hau⟩ ⟨b, ⟨hbC, hcb⟩, hbv⟩
  by_contra hne
  have hdisj : ∀ t ∈ C, r c t → t ∈ u → t ∉ v := fun t ht h h1 h2 => hne ⟨t, ⟨ht, h⟩, h1, h2⟩
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → (∀ t ∈ C, r c t → t ∈ u ∨ t ∈ v) →
      (∀ t ∈ C, r c t → t ∈ u → t ∉ v) → ∀ a b, a ∈ C → r c a → a ∈ u → b ∈ C → r c b → b ∈ v →
      r a b := by
    intro u v hu hv huv hdisj a b haC hca hau hbC hcb hbv
    have hA : IsPreconnected (insert c (C ∩ ({t | r c t} ∩ u))) := by
      refine isPreconnected_insert_inter hC hc ((hr.isOpen_gt c).inter hu)
        ((hr.isOpen_lt c).union ((hr.isOpen_gt c).inter hv)) ?_ ?_
      · intro t ht htc
        rcases hr.total htc with h | h
        · exact Or.inr (Or.inl h)
        · rcases huv t ht h with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro t ht ⟨h1, h2⟩ (h3 | ⟨-, h3⟩)
        · exact hr.asymm h1 h3
        · exact hdisj t ht h1 h2 h3
    have hb : b ∉ insert c (C ∩ ({t | r c t} ∩ u)) := by
      rintro (rfl | ⟨-, -, h⟩)
      · exact hr.irrefl _ hcb
      · exact hdisj b hbC hcb h hbv
    rcases hr.all_or_all hA hb with h | h
    · exact absurd hcb (hr.asymm (h c (mem_insert _ _)))
    · exact h a (mem_insert_of_mem c ⟨haC, hca, hau⟩)
  have h1 := key u v hu hv (fun t ht h => huv ⟨ht, h⟩) hdisj a b haC hca hau hbC hcb hbv
  have h2 := key v u hv hu (fun t ht h => (huv ⟨ht, h⟩).symm)
    (fun t ht h hv hu => hdisj t ht h hu hv) b a hbC hcb hbv haC hca hau
  exact hr.asymm h1 h2

/-- (F3), second part: `c` lies in the closure of the part after `c`. -/
theorem mem_closure_gt (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {c a : X}
    (hc : c ∈ C) (ha : a ∈ C) (h : r c a) : c ∈ closure {t | t ∈ C ∧ r c t} := by
  rw [mem_closure_iff]
  intro W hW hcW
  by_contra hne
  have hcov : C ⊆ {t | r c t} ∪ (W ∪ {t | r t c}) := by
    intro t _
    by_cases htc : t = c
    · exact Or.inr (Or.inl (htc ▸ hcW))
    · rcases hr.total htc with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  obtain ⟨t, ht, h1, h2 | h2⟩ := hC _ _ (hr.isOpen_gt c) (hW.union (hr.isOpen_lt c)) hcov
    ⟨a, ha, h⟩ ⟨c, hc, Or.inl hcW⟩
  · exact hne ⟨t, h2, ht, h1⟩
  · exact hr.asymm h1 h2

/-- (F3), third part: the relation is dense on a connected set. -/
theorem exists_between (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {a b : X}
    (ha : a ∈ C) (hb : b ∈ C) (hab : r a b) : ∃ t ∈ C, r a t ∧ r t b := by
  have hcov : C ⊆ {t | r a t} ∪ {t | r t b} := by
    intro t _
    by_cases h : r t b
    · exact Or.inr h
    rcases eq_or_ne t b with rfl | hne
    · exact Or.inl hab
    · exact Or.inl (hr.trans hC ha hb hab ((hr.total hne).resolve_left h))
  obtain ⟨t, ht, h1, h2⟩ := hC _ _ (hr.isOpen_gt a) (hr.isOpen_lt b) hcov ⟨b, hb, hab⟩ ⟨a, ha, hab⟩
  exact ⟨t, ht, h1, h2⟩

/-- For `a < q` in a connected set `C` the half-open interval `(a, q]` is connected and has `a` in
its closure. -/
theorem exists_interval (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) {a q : X}
    (ha : a ∈ C) (hq : q ∈ C) (haq : r a q) :
    ∃ J : Set X, IsPreconnected J ∧ q ∈ J ∧ a ∈ closure J ∧
      ∀ t ∈ J, t ∈ C ∧ r a t ∧ (t = q ∨ r t q) := by
  have h1 : IsPreconnected {t | t ∈ C ∧ r t q} := hr.swap.isPreconnected_gt hC hq
  have ha1 : a ∈ {t | t ∈ C ∧ r t q} := ⟨ha, haq⟩
  have h2 : IsPreconnected {t | t ∈ {t | t ∈ C ∧ r t q} ∧ r a t} := hr.isPreconnected_gt h1 ha1
  obtain ⟨c, hcC, hac, hcq⟩ := hr.exists_between hC ha hq haq
  have h3 : a ∈ closure {t | t ∈ {t | t ∈ C ∧ r t q} ∧ r a t} :=
    hr.mem_closure_gt h1 ha1 ⟨hcC, hcq⟩ hac
  have hqcl : q ∈ closure {t | t ∈ {t | t ∈ C ∧ r t q} ∧ r a t} := by
    have h4 : IsPreconnected {t | t ∈ C ∧ r a t} := hr.isPreconnected_gt hC ha
    refine closure_mono ?_ (hr.swap.mem_closure_gt h4 (c := q) (a := c) ⟨hq, haq⟩ ⟨hcC, hac⟩ hcq)
    exact fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
  refine ⟨insert q {t | t ∈ {t | t ∈ C ∧ r t q} ∧ r a t}, ?_, mem_insert _ _,
    closure_mono (subset_insert _ _) h3, ?_⟩
  · exact h2.subset_closure (subset_insert _ _) (insert_subset hqcl subset_closure)
  · rintro t (rfl | ht)
    · exact ⟨hq, haq, Or.inl rfl⟩
    · exact ⟨ht.1.1, ht.2, Or.inr ht.1.2⟩

/-- A nonempty finite subset of a connected set has a first point. -/
theorem exists_first_finite (hr : IsOpenTournament r) {C F : Set X} (hC : IsPreconnected C)
    (hF : F.Finite) (hFC : F ⊆ C) (hne : F.Nonempty) : ∃ m ∈ F, ∀ t ∈ F, t = m ∨ r m t := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a F _ _ ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨a, mem_insert _ _, fun t ht => Or.inl (by simpa using ht)⟩
    obtain ⟨m, hm, hmin⟩ := ih ((subset_insert _ _).trans hFC) hF
    have haC : a ∈ C := hFC (mem_insert _ _)
    have hmC : m ∈ C := hFC (mem_insert_of_mem _ hm)
    by_cases ham : r a m
    · refine ⟨a, mem_insert _ _, ?_⟩
      rintro t (rfl | ht)
      · exact Or.inl rfl
      · rcases hmin t ht with rfl | h
        · exact Or.inr ham
        · exact Or.inr (hr.trans hC haC hmC ham h)
    · refine ⟨m, mem_insert_of_mem _ hm, ?_⟩
      rintro t (rfl | ht)
      · rcases eq_or_ne t m with h | h
        · exact Or.inl h
        · exact Or.inr ((hr.total h).resolve_left ham)
      · exact hmin t ht

/-- A nonempty compact subset of a connected set has a first point. -/
theorem exists_first (hr : IsOpenTournament r) {C K : Set X} (hC : IsPreconnected C)
    (hK : IsCompact K) (hKC : K ⊆ C) (hne : K.Nonempty) : ∃ m ∈ K, ∀ t ∈ K, t = m ∨ r m t := by
  by_contra hcon
  push Not at hcon
  have hcov : K ⊆ ⋃ t ∈ K, {y | r t y} := by
    intro m hm
    obtain ⟨t, ht, htm, h⟩ := hcon m hm
    exact mem_iUnion₂.2 ⟨t, ht, (hr.total htm).resolve_right h⟩
  obtain ⟨F, hFK, hF, hKF⟩ := hK.elim_finite_subcover_image (fun t _ => hr.isOpen_gt t) hcov
  have hFne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (hKF hy)
    exact ⟨t, ht⟩
  obtain ⟨m, hm, hmin⟩ := hr.exists_first_finite hC hF (hFK.trans hKC) hFne
  obtain ⟨t, ht, htm⟩ := mem_iUnion₂.1 (hKF (hFK hm))
  rcases hmin t ht with rfl | h
  · exact hr.irrefl _ htm
  · exact hr.asymm h htm

/-- The two open sets used for the continuity of the first point: if `x` is the first point of
`K ∩ C`, there are open sets `P ∋ x`, `P ⊆ O`, and `G ⊇ K ∩ C` such that a point of `G ∩ C` before
some point of `P ∩ C` lies in `O`. -/
theorem exists_open_pair (hr : IsOpenTournament r) {C K O : Set X} (hC : IsPreconnected C)
    (hCc : IsClosed C) (hK : IsCompact K) {x : X} (hxC : x ∈ C) (hO : IsOpen O) (hxO : x ∈ O)
    (hfirst : ∀ t ∈ K, t ∈ C → t = x ∨ r x t) :
    ∃ P G : Set X, IsOpen P ∧ IsOpen G ∧ x ∈ P ∧ P ⊆ O ∧ (∀ t ∈ K, t ∈ C → t ∈ G) ∧
      ∀ w ∈ C, w ∈ G → ∀ q ∈ C, q ∈ P → r w q → w ∈ O := by
  by_cases h : ∀ t ∈ K, t ∈ C → t ∈ O
  · exact ⟨O, O, hO, hO, hxO, Subset.rfl, h, fun w _ hw _ _ _ _ => hw⟩
  push Not at h
  obtain ⟨y, hyK, hyC, hyO⟩ := h
  obtain ⟨z, hz, hzmin⟩ := hr.exists_first hC ((hK.inter_right hCc).diff hO)
    (fun t ht => ht.1.2) ⟨y, ⟨hyK, hyC⟩, hyO⟩
  have hxz : r x z := (hfirst z hz.1.1 hz.1.2).resolve_left (fun h => hz.2 (h ▸ hxO))
  obtain ⟨c, hcC, hxc, hcz⟩ := hr.exists_between hC hxC hz.1.2 hxz
  refine ⟨O ∩ {t | r t c}, O ∪ {t | r c t}, hO.inter (hr.isOpen_lt c), hO.union (hr.isOpen_gt c),
    ⟨hxO, hxc⟩, inter_subset_left, ?_, ?_⟩
  · intro t htK htC
    by_cases htO : t ∈ O
    · exact Or.inl htO
    · rcases hzmin t ⟨⟨htK, htC⟩, htO⟩ with rfl | h
      · exact Or.inr hcz
      · exact Or.inr (hr.trans hC hcC hz.1.2 hcz h)
  · rintro w hwC (hw | hw) q hqC ⟨-, hqc⟩ hwq
    · exact hw
    · exact absurd hqc (hr.asymm (hr.trans hC hcC hwC hw hwq))

/-! ### Components and quasi-components -/

/-- (F1) for quasi-components. -/
theorem quasi_all_or_all (hr : IsOpenTournament r) {q x : X} (hx : x ∉ quasiComponent q) :
    (∀ t ∈ quasiComponent q, r x t) ∨ ∀ t ∈ quasiComponent q, r t x := by
  obtain ⟨H, hH, hqH, hxH⟩ : ∃ H : Set X, IsClopen H ∧ q ∈ H ∧ x ∉ H := by
    by_contra hcon
    push Not at hcon
    exact hx hcon
  have key : ∀ {r : X → X → Prop}, IsOpenTournament r → IsClopen (H ∩ {t | r x t}) := by
    intro r hr
    refine ⟨?_, hH.2.inter (hr.isOpen_gt x)⟩
    have : H ∩ {t | r x t} = H ∩ {t | r t x}ᶜ := by
      ext t
      refine and_congr_right fun ht => ⟨fun h h' => hr.asymm h h', fun h => ?_⟩
      exact (hr.total (fun h' : x = t => hxH (by rw [h']; exact ht))).resolve_right h
    rw [this]
    exact hH.1.inter (hr.isOpen_lt x).isClosed_compl
  rcases hr.total (fun h => hxH (h ▸ hqH) : x ≠ q) with h | h
  · exact Or.inl fun t ht => (quasiComponent_subset (key hr) ⟨hqH, h⟩ ht).2
  · exact Or.inr fun t ht => (quasiComponent_subset (key hr.swap) ⟨hqH, h⟩ ht).2

/-- (F5), Gutev and Nogura: quasi-components are connected. -/
theorem isPreconnected_quasiComponent (hr : IsOpenTournament r) (q : X) :
    IsPreconnected (quasiComponent q) := by
  set Q := quasiComponent q with hQdef
  have hQeq : ∀ y ∈ Q, quasiComponent y = Q := fun y hy => quasiComponent_eq hy
  rintro u v hu hv huv ⟨a₀, ha₀Q, ha₀⟩ ⟨b₀, hb₀Q, hb₀⟩
  by_contra hne
  have hd : ∀ t ∈ Q, t ∈ u → t ∉ v := fun t ht h1 h2 => hne ⟨t, ht, h1, h2⟩
  have hQc : IsClosed Q := isClosed_quasiComponent q
  -- if one of the two parts has no first and no last point of `Q`, it is clopen
  have hend : ∀ u v : Set X, IsOpen u → IsOpen v → Q ⊆ u ∪ v → (∀ t ∈ Q, t ∈ u → t ∉ v) →
      (Q ∩ u).Nonempty → (Q ∩ v).Nonempty →
      ∃ a ∈ Q ∩ u, (∀ t ∈ Q, ¬ r t a) ∨ ∀ t ∈ Q, ¬ r a t := by
    rintro u v hu hv huv hd ⟨a₀, ha₀Q, ha₀⟩ ⟨b₀, hb₀Q, hb₀⟩
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed (Q ∩ u) := by
      have : Q ∩ u = Q ∩ vᶜ := by
        ext t
        exact and_congr_right fun ht => ⟨hd t ht, fun h => (huv ht).resolve_right h⟩
      rw [this]
      exact hQc.inter hv.isClosed_compl
    have hop : IsOpen (Q ∩ u) := by
      rw [isOpen_iff_mem_nhds]
      rintro t ⟨htQ, htu⟩
      obtain ⟨⟨a', ha'Q, ha'⟩, b', hb'Q, hb'⟩ := hcon t ⟨htQ, htu⟩
      filter_upwards [(hr.isOpen_gt a').mem_nhds ha', (hr.isOpen_lt b').mem_nhds hb',
        hu.mem_nhds htu] with x h1 h2 h3
      refine ⟨?_, h3⟩
      by_contra hxQ
      rcases hr.quasi_all_or_all hxQ with h | h
      · exact hr.asymm h1 (h a' ha'Q)
      · exact hr.asymm h2 (h b' hb'Q)
    have : b₀ ∈ Q ∩ u := by
      have h1 := quasiComponent_subset ⟨hcl, hop⟩ (⟨ha₀Q, ha₀⟩ : a₀ ∈ Q ∩ u)
      rw [hQeq a₀ ha₀Q] at h1
      exact h1 hb₀Q
    exact hd b₀ hb₀Q this.2 hb₀
  -- the first and the last point of `Q` cannot be separated
  have hsep : ∀ u v : Set X, IsOpen u → IsOpen v → Q ⊆ u ∪ v → (∀ t ∈ Q, t ∈ u → t ∉ v) →
      ∀ a ∈ Q ∩ u, ∀ b ∈ Q ∩ v, (∀ t ∈ Q, ¬ r t a) → (∀ t ∈ Q, ¬ r b t) → False := by
    rintro u v hu hv huv hd a ⟨haQ, hau⟩ b ⟨hbQ, hbv⟩ hafirst hblast
    have hclu : IsClosed (Q ∩ u) := by
      have : Q ∩ u = Q ∩ vᶜ := by
        ext t
        exact and_congr_right fun ht => ⟨hd t ht, fun h => (huv ht).resolve_right h⟩
      rw [this]
      exact hQc.inter hv.isClosed_compl
    have hclv : IsClosed (Q ∩ v) := by
      have : Q ∩ v = Q ∩ uᶜ := by
        ext t
        exact and_congr_right fun ht =>
          ⟨fun h h' => hd t ht h' h, fun h => (huv ht).resolve_left h⟩
      rw [this]
      exact hQc.inter hu.isClosed_compl
    have hD : IsOpen ((Q ∩ u) ∪ {x | r x a}) := by
      have : (Q ∩ u) ∪ {x | r x a} = ({x | r x b} ∩ (Q ∩ v)ᶜ) ∪ {x | r x a} := by
        ext x
        constructor
        · rintro (⟨hxQ, hxu⟩ | h)
          · refine Or.inl ⟨(hr.total ?_).resolve_right (hblast x hxQ), fun h => hd x hxQ hxu h.2⟩
            rintro rfl
            exact hd x hxQ hxu hbv
          · exact Or.inr h
        · rintro (⟨hxb, hxv⟩ | h)
          · by_cases hxQ : x ∈ Q
            · exact Or.inl ⟨hxQ, (huv hxQ).resolve_right fun h => hxv ⟨hxQ, h⟩⟩
            · rcases hr.quasi_all_or_all hxQ with h | h
              · exact Or.inr (h a haQ)
              · exact absurd (h b hbQ) (hr.asymm hxb)
          · exact Or.inr h
      rw [this]
      exact ((hr.isOpen_lt b).inter hclv.isOpen_compl).union (hr.isOpen_lt a)
    have hE : IsOpen ((Q ∩ v) ∪ {x | r b x}) := by
      have : (Q ∩ v) ∪ {x | r b x} = ({x | r a x} ∩ (Q ∩ u)ᶜ) ∪ {x | r b x} := by
        ext x
        constructor
        · rintro (⟨hxQ, hxv⟩ | h)
          · refine Or.inl ⟨(hr.total ?_).resolve_right (hafirst x hxQ), fun h => hd x hxQ h.2 hxv⟩
            rintro rfl
            exact hd _ hxQ hau hxv
          · exact Or.inr h
        · rintro (⟨hxa, hxu⟩ | h)
          · by_cases hxQ : x ∈ Q
            · exact Or.inl ⟨hxQ, (huv hxQ).resolve_left fun h => hxu ⟨hxQ, h⟩⟩
            · rcases hr.quasi_all_or_all hxQ with h | h
              · exact absurd (h a haQ) (hr.asymm hxa)
              · exact Or.inr (h b hbQ)
          · exact Or.inr h
      rw [this]
      exact ((hr.isOpen_gt a).inter hclu.isOpen_compl).union (hr.isOpen_gt b)
    have hcompl : ((Q ∩ u) ∪ {x | r x a})ᶜ = (Q ∩ v) ∪ {x | r b x} := by
      ext x
      constructor
      · intro hx
        by_cases hxQ : x ∈ Q
        · exact Or.inl ⟨hxQ, (huv hxQ).resolve_left fun h => hx (Or.inl ⟨hxQ, h⟩)⟩
        · rcases hr.quasi_all_or_all hxQ with h | h
          · exact absurd (Or.inr (h a haQ)) hx
          · exact Or.inr (h b hbQ)
      · rintro (⟨hxQ, hxv⟩ | hbx) (⟨hxQ', hxu⟩ | hxa)
        · exact hd x hxQ hxu hxv
        · exact hafirst x hxQ hxa
        · exact hblast x hxQ' hbx
        · by_cases hxQ : x ∈ Q
          · exact hafirst x hxQ hxa
          · rcases hr.quasi_all_or_all hxQ with h | h
            · exact hr.asymm hbx (h b hbQ)
            · exact hr.asymm hxa (h a haQ)
    have hclopen : IsClopen ((Q ∩ u) ∪ {x | r x a}) :=
      ⟨isOpen_compl_iff.1 (hcompl ▸ hE), hD⟩
    have hb : b ∈ (Q ∩ u) ∪ {x | r x a} := by
      have h1 := quasiComponent_subset hclopen (Or.inl ⟨haQ, hau⟩ : a ∈ (Q ∩ u) ∪ {x | r x a})
      rw [hQeq a haQ] at h1
      exact h1 hbQ
    rcases hb with hb | hb
    · exact hd b hbQ hb.2 hbv
    · exact hafirst b hbQ hb
  have huv' : Q ⊆ v ∪ u := by rwa [union_comm]
  have hd' : ∀ t ∈ Q, t ∈ v → t ∉ u := fun t ht h1 h2 => hd t ht h2 h1
  obtain ⟨a, ha, ha'⟩ := hend u v hu hv huv hd ⟨a₀, ha₀Q, ha₀⟩ ⟨b₀, hb₀Q, hb₀⟩
  obtain ⟨b, hb, hb'⟩ := hend v u hv hu huv' hd' ⟨b₀, hb₀Q, hb₀⟩ ⟨a₀, ha₀Q, ha₀⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hd a ha.1 ha.2 hb.2
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact (hr.total hab).elim (hb' a ha.1) (ha' b hb.1)
  · exact hsep u v hu hv huv hd a ha b hb ha' hb'
  · exact hsep v u hv hu huv' hd' b hb a ha hb' ha'
  · exact (hr.total hab).elim (ha' b hb.1) (hb' a ha.1)

/-- (F5) Components and quasi-components agree. -/
theorem quasiComponent_eq_connectedComponent (hr : IsOpenTournament r) :
    (quasiComponent : X → Set X) = connectedComponent := by
  funext x
  refine Subset.antisymm ?_ ?_
  · exact (hr.isPreconnected_quasiComponent x).subset_connectedComponent (mem_quasiComponent_self x)
  · intro y hy s hs hx
    exact hs.connectedComponent_subset hx hy

end IsOpenTournament

end

/-! ## From finite sets to compact sets (Section 4 of the written proof) -/

section
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

theorem continuous_insert_vietoris (R : Set X) : Continuous fun t : X => insert t R := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  constructor
  · intro U hU
    by_cases h : R ⊆ U
    · have : (fun t : X => insert t R) ⁻¹' U.powerset = U := by
        ext t; exact ⟨fun h' => h' (mem_insert _ _), fun h' => insert_subset h' h⟩
      rwa [this]
    · have : (fun t : X => insert t R) ⁻¹' U.powerset = ∅ := by
        ext t
        exact ⟨fun h' => h ((subset_insert _ _).trans h'), fun h' => absurd h' (notMem_empty t)⟩
      rw [this]
      exact isOpen_empty
  · intro U hU
    by_cases h : R ⊆ U
    · have : (fun t : X => insert t R) ⁻¹' U.powerset = U := by
        ext t; exact ⟨fun h' => h' (mem_insert _ _), fun h' => insert_subset h' h⟩
      rwa [this]
    · have : (fun t : X => insert t R) ⁻¹' U.powerset = ∅ := by
        ext t
        exact ⟨fun h' => h ((subset_insert _ _).trans h'), fun h' => absurd h' (notMem_empty t)⟩
      rw [this]
      exact isClosed_empty

theorem continuous_pair : Continuous fun p : X × X => ({p.1, p.2} : Set X) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  have key : ∀ U : Set X, (fun p : X × X => ({p.1, p.2} : Set X)) ⁻¹' U.powerset = U ×ˢ U := by
    intro U
    ext p
    simp only [mem_preimage, mem_powerset_iff, insert_subset_iff, singleton_subset_iff, mem_prod]
  exact ⟨fun U hU => key U ▸ hU.prod hU, fun U hU => key U ▸ hU.prod hU⟩

/-- The relation of a selection: `x` comes before `y` if `x` is chosen from `{x, y}`. -/
def rel (g : Set X → X) (x y : X) : Prop := x ≠ y ∧ g {x, y} = x

theorem isOpenTournament_rel [T2Space X] {D : Set (Set X)} (hD : ∀ x y : X, ({x, y} : Set X) ∈ D)
    {g : Set X → X} (hg : IsSelection D g) : IsOpenTournament (rel g) where
  isOpen := by
    have hcont : Continuous fun p : X × X => g {p.1, p.2} :=
      hg.1.comp_continuous continuous_pair fun p => hD p.1 p.2
    have : {p : X × X | rel g p.1 p.2} =
        {p : X × X | p.1 ≠ p.2} ∩ {p : X × X | g {p.1, p.2} ≠ p.2} := by
      ext p
      refine and_congr_right fun hne => ⟨fun h h' => hne (h.symm.trans h'), fun h => ?_⟩
      rcases hg.2 _ (hD p.1 p.2) with h' | h'
      · exact h'
      · exact absurd h' h
    rw [this]
    exact (isOpen_ne_fun continuous_fst continuous_snd).inter (isOpen_ne_fun hcont continuous_snd)
  asymm := by
    rintro x y ⟨hne, h1⟩ ⟨-, h2⟩
    rw [pair_comm] at h2
    exact hne (h1.symm.trans h2)
  total := by
    intro x y hne
    rcases hg.2 _ (hD x y) with h | h
    · exact Or.inl ⟨hne, h⟩
    · refine Or.inr ⟨hne.symm, ?_⟩
      rw [pair_comm]
      exact h

omit [TopologicalSpace X] in
theorem pair_mem_finiteSets (x y : X) : ({x, y} : Set X) ∈ finiteSets X :=
  ⟨insert_nonempty _ _, (finite_singleton y).insert x⟩

/-- **Lemma 4 (moving a point).** Let `R` be finite and let `a`, `q` be points of a connected set
`C`, `a` before `q`, such that no point of `R ∩ C` lies strictly between them. If `q` is chosen from
`R ∪ {q}`, then `a` is chosen from `R ∪ {a}`; otherwise the same point is chosen from both sets. -/
theorem move [T2Space X] {g : Set X → X} (hg : IsSelection (finiteSets X) g) {r : X → X → Prop}
    (hr : IsOpenTournament r) {R : Set X} (hR : R.Finite) {C : Set X} (hC : IsPreconnected C)
    {a q : X} (ha : a ∈ C) (hq : q ∈ C) (haq : r a q) (hqR : q ∉ R)
    (hno : ∀ t ∈ R, t ∈ C → r a t → ¬ r t q) :
    (g (insert q R) = q → g (insert a R) = a) ∧
      (g (insert q R) ≠ q → g (insert a R) = g (insert q R)) := by
  obtain ⟨J, hJ, hqJ, haJ, hJmem⟩ := hr.exists_interval hC ha hq haq
  have hJR : ∀ t ∈ J, t ∉ R := by
    intro t ht htR
    obtain ⟨htC, hat, rfl | htq⟩ := hJmem t ht
    · exact hqR htR
    · exact hno t htR htC hat htq
  have hfin : ∀ t, insert t R ∈ finiteSets X := fun t => ⟨insert_nonempty _ _, hR.insert t⟩
  have hφ : Continuous fun t => g (insert t R) :=
    hg.1.comp_continuous (continuous_insert_vietoris R) hfin
  have hφmem : ∀ t, g (insert t R) = t ∨ g (insert t R) ∈ R := fun t => hg.2 _ (hfin t)
  have hT : IsClosed {t | g (insert t R) = t} := isClosed_eq hφ continuous_id
  -- a closed set that contains `q` and is disjoint on `J` from a complementary closed set
  have key : ∀ A B : Set X, IsClosed A → IsClosed B → J ⊆ A ∪ B → (∀ t ∈ J, t ∈ A → t ∉ B) →
      q ∈ A → a ∈ A := by
    intro A B hA hB hcov hd hqA
    have hJA : J ⊆ A := by
      by_contra hcon
      obtain ⟨t, htJ, htA⟩ := not_subset.1 hcon
      obtain ⟨y, hyJ, hyA, hyB⟩ := isPreconnected_closed_iff.1 hJ A B hA hB hcov ⟨q, hqJ, hqA⟩
        ⟨t, htJ, (hcov htJ).resolve_left htA⟩
      exact hd y hyJ hyA hyB
    exact closure_minimal hJA hA haJ
  constructor
  · intro hgq
    refine key {t | g (insert t R) = t} ((fun t => g (insert t R)) ⁻¹' R) hT
      (hR.isClosed.preimage hφ) (fun t _ => hφmem t) ?_ hgq
    intro t ht h1 h2
    have h2' : g (insert t R) ∈ R := h2
    rw [h1] at h2'
    exact hJR t ht h2'
  · intro hgq
    refine key {t | g (insert t R) = g (insert q R)}
      ({t | g (insert t R) = t} ∪ (fun t => g (insert t R)) ⁻¹' (R \ {g (insert q R)}))
      (isClosed_eq hφ continuous_const) (hT.union ((hR.subset sdiff_subset).isClosed.preimage hφ))
      ?_ ?_ rfl
    · intro t _
      by_cases h : g (insert t R) = g (insert q R)
      · exact Or.inl h
      · rcases hφmem t with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨h', h⟩)
    · rintro t ht h1 (h2 | h2)
      · have h3 : g (insert q R) ∈ R := (hφmem q).resolve_left hgq
        have h1' : g (insert t R) = g (insert q R) := h1
        have h2' : g (insert t R) = t := h2
        rw [← h1', h2'] at h3
        exact hJR t ht h3
      · exact h2.2 h1

/-- **Lemma 5.** Adding a point between two points of `S` in the same connected set does not change
the value. -/
theorem insert_between [T2Space X] {g : Set X → X} (hg : IsSelection (finiteSets X) g)
    {r : X → X → Prop} (hr : IsOpenTournament r) {S : Set X} (hS : S.Finite) {C : Set X}
    (hC : IsPreconnected C) {a b q : X} (haS : a ∈ S) (hbS : b ∈ S) (ha : a ∈ C) (hb : b ∈ C)
    (hq : q ∈ C) (haq : r a q) (hqb : r q b) : g (insert q S) = g S := by
  by_cases hqS : q ∈ S
  · rw [insert_eq_of_mem hqS]
  -- the last point before `q` and the first point after `q`
  obtain ⟨a', ⟨ha'S, ha'C, ha'q⟩, ha'last⟩ := hr.swap.exists_first_finite hC
    (F := {t | t ∈ S ∧ t ∈ C ∧ r t q}) (hS.subset fun t ht => ht.1) (fun t ht => ht.2.1)
    ⟨a, haS, ha, haq⟩
  obtain ⟨b', ⟨hb'S, hb'C, hb'q⟩, hb'first⟩ := hr.exists_first_finite hC
    (F := {t | t ∈ S ∧ t ∈ C ∧ r q t}) (hS.subset fun t ht => ht.1) (fun t ht => ht.2.1)
    ⟨b, hbS, hb, hqb⟩
  have h1 := move hg hr hS hC ha'C hq ha'q hqS fun t htS htC h1 h2 => by
    rcases ha'last t ⟨htS, htC, h2⟩ with rfl | h
    · exact hr.irrefl _ h1
    · exact hr.asymm h1 h
  have h2 := move hg hr.swap hS hC hb'C hq hb'q hqS fun t htS htC h1 h2 => by
    rcases hb'first t ⟨htS, htC, h2⟩ with rfl | h
    · exact hr.irrefl _ h1
    · exact hr.asymm h1 h
  rw [insert_eq_of_mem ha'S] at h1
  rw [insert_eq_of_mem hb'S] at h2
  by_cases h : g (insert q S) = q
  · have h3 : a' = b' := (h1.1 h).symm.trans (h2.1 h)
    exact absurd hb'q (hr.asymm (h3 ▸ ha'q))
  · exact (h1.2 h).symm

/-- The first and the last points of the traces of `K` on the components of `X`. -/
def ends (r : X → X → Prop) (K : Set X) : Set X :=
  {m | m ∈ K ∧ ((∀ t ∈ K, t ∈ connectedComponent m → t = m ∨ r m t) ∨
    ∀ t ∈ K, t ∈ connectedComponent m → t = m ∨ r t m)}

theorem ends_subset (r : X → X → Prop) (K : Set X) : ends r K ⊆ K := fun _ h => h.1

theorem ends_swap (r : X → X → Prop) (K : Set X) : ends (fun x y => r y x) K = ends r K := by
  ext m
  exact and_congr_right fun _ => or_comm

theorem finite_ends {r : X → X → Prop} (hr : IsOpenTournament r) {K : Set X}
    (hK : (connectedComponent '' K).Finite) : (ends r K).Finite := by
  have key : ∀ {r : X → X → Prop}, IsOpenTournament r →
      {m | m ∈ K ∧ ∀ t ∈ K, t ∈ connectedComponent m → t = m ∨ r m t}.Finite := by
    intro r hr
    refine Set.Finite.of_finite_image (f := connectedComponent)
      (hK.subset (image_mono fun m hm => hm.1)) ?_
    rintro m ⟨hmK, hm⟩ m' ⟨hm'K, hm'⟩ hmm'
    by_contra hne
    have h1 := (hm m' hm'K (by rw [hmm']; exact mem_connectedComponent)).resolve_left (Ne.symm hne)
    have h2 := (hm' m hmK (by rw [← hmm']; exact mem_connectedComponent)).resolve_left hne
    exact hr.asymm h1 h2
  refine ((key hr).union (key hr.swap)).subset ?_
  rintro m ⟨hmK, h | h⟩
  · exact Or.inl ⟨hmK, h⟩
  · exact Or.inr ⟨hmK, h⟩

/-- Every compact set has a first point in each component that it meets. -/
theorem exists_first_end {r : X → X → Prop} (hr : IsOpenTournament r) {K : Set X}
    (hK : IsCompact K) {t : X} (ht : t ∈ K) :
    ∃ a ∈ ends r K, a ∈ connectedComponent t ∧ (t = a ∨ r a t) := by
  obtain ⟨a, ⟨haK, haC⟩, hmin⟩ := hr.exists_first (C := connectedComponent t)
    isPreconnected_connectedComponent (hK.inter_right isClosed_connectedComponent)
    inter_subset_right ⟨t, ht, mem_connectedComponent⟩
  refine ⟨a, ⟨haK, Or.inl fun s hsK hs => hmin s ⟨hsK, ?_⟩⟩, haC,
    hmin t ⟨ht, mem_connectedComponent⟩⟩
  rwa [connectedComponent_eq haC]

theorem exists_ends_around {r : X → X → Prop} (hr : IsOpenTournament r) {K : Set X}
    (hK : IsCompact K) {t : X} (ht : t ∈ K) (htE : t ∉ ends r K) :
    ∃ a ∈ ends r K, ∃ b ∈ ends r K, a ∈ connectedComponent t ∧ b ∈ connectedComponent t ∧
      r a t ∧ r t b := by
  obtain ⟨a, ha, haC, hat⟩ := exists_first_end hr hK ht
  obtain ⟨b, hb, hbC, hbt⟩ := exists_first_end hr.swap hK ht
  rw [ends_swap] at hb
  refine ⟨a, ha, b, hb, haC, hbC, hat.resolve_left ?_, hbt.resolve_left ?_⟩
  · rintro rfl
    exact htE ha
  · rintro rfl
    exact htE hb

/-- Between `ends r K` and `K` the value of the selection does not change. -/
theorem value_eq_ends [T2Space X] {g : Set X → X} (hg : IsSelection (finiteSets X) g)
    {r : X → X → Prop} (hr : IsOpenTournament r) {K : Set X} (hK : IsCompact K)
    (hE : (ends r K).Finite) {S : Set X} (hS : S.Finite) (h1 : ends r K ⊆ S) (h2 : S ⊆ K) :
    g S = g (ends r K) := by
  have key : ∀ D : Set X, D.Finite → D ⊆ K → g (D ∪ ends r K) = g (ends r K) := by
    intro D hD
    induction D, hD using Set.Finite.induction_on with
    | empty => intro _; rw [empty_union]
    | @insert t D _ hDf ih =>
      intro hDK
      have ih' := ih ((subset_insert _ _).trans hDK)
      rw [insert_union]
      by_cases htE : t ∈ ends r K
      · rw [insert_eq_of_mem (Or.inr htE)]
        exact ih'
      obtain ⟨a, ha, b, hb, haC, hbC, hat, htb⟩ :=
        exists_ends_around hr hK (hDK (mem_insert _ _)) htE
      rw [insert_between hg hr (hDf.union hE) (C := connectedComponent t)
        isPreconnected_connectedComponent (Or.inr ha) (Or.inr hb) haC hbC mem_connectedComponent
        hat htb]
      exact ih'
  have := key S hS h2
  rwa [union_eq_self_of_subset_right h1] at this

/-- An open set of the Vietoris topology that contains `K` contains all sets between some finite
subset of `K` and `K`. -/
theorem exists_finite_subset {N : Set (Set X)} (hN : IsOpen N) {K : Set X} (hK : K ∈ N) :
    ∃ F ⊆ K, F.Finite ∧ ∀ T, F ⊆ T → T ⊆ K → T ∈ N := by
  obtain ⟨_, ⟨u, ⟨hu, -⟩, rfl⟩, ⟨hKu, hKm⟩, hsub⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hK hN
  have hK' : ∀ U ∈ u, ∃ y, y ∈ K ∧ y ∈ U := hKm
  choose y hyK hyU using hK'
  have := hu.to_subtype
  refine ⟨range fun U : u => y U U.2, range_subset_iff.2 fun U => hyK U U.2, finite_range _, ?_⟩
  intro T hFT hTK
  exact hsub ⟨hTK.trans hKu, fun U hU => ⟨y U hU, hFT ⟨⟨U, hU⟩, rfl⟩, hyU U hU⟩⟩

/-- Neighbourhoods of `E` in the Vietoris topology in terms of open neighbourhoods of its points. -/
theorem exists_family {N : Set (Set X)} (hN : IsOpen N) {E : Set X} (hE : E ∈ N) :
    ∃ V : X → Set X, (∀ s ∈ E, IsOpen (V s) ∧ s ∈ V s) ∧
      ∀ T : Set X, T ⊆ ⋃ s ∈ E, V s → (∀ s ∈ E, (T ∩ V s).Nonempty) → T ∈ N := by
  obtain ⟨_, ⟨u, ⟨hu, huo⟩, rfl⟩, ⟨hEu, hEm⟩, hsub⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hE hN
  refine ⟨fun s => ⋂ U ∈ {U | U ∈ u ∧ s ∈ U}, U, fun s _ => ⟨?_, ?_⟩, fun T hT hTm => hsub ⟨?_, ?_⟩⟩
  · have hfinU : {U | U ∈ u ∧ s ∈ U}.Finite := hu.subset fun U hU => hU.1
    exact hfinU.isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro t ht
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hT ht)
    obtain ⟨U, hU, hsU⟩ := hEu hs
    exact ⟨U, hU, mem_iInter₂.1 hts U ⟨hU, hsU⟩⟩
  · intro U hU
    obtain ⟨s, hs, hsU⟩ := hEm U hU
    obtain ⟨t, ht, hts⟩ := hTm s hs
    exact ⟨t, ht, mem_iInter₂.1 hts U ⟨hU, hsU⟩⟩

/-- **The continuity of the extension** (statement (2) in Section 4 of the written proof), in the
case that the value `x` is the first point of its component: near `K` all values on finite sets are
near `x`. -/
theorem exists_nhds [T2Space X] {g : Set X → X} (hg : IsSelection (finiteSets X) g)
    {r : X → X → Prop} (hr : IsOpenTournament r) {K : Set X} (hK : IsCompact K)
    (hEfin : (ends r K).Finite) (hEne : (ends r K).Nonempty) {O : Set X} (hO : IsOpen O)
    (hxO : g (ends r K) ∈ O)
    (hfirst : ∀ t ∈ K, t ∈ connectedComponent (g (ends r K)) →
      t = g (ends r K) ∨ r (g (ends r K)) t) :
    ∃ N : Set (Set X), IsOpen N ∧ K ∈ N ∧ ∀ S ∈ N, S.Finite → g S ∈ O := by
  classical
  have hEmem : ends r K ∈ finiteSets X := ⟨hEne, hEfin⟩
  have hxE : g (ends r K) ∈ ends r K := hg.2 _ hEmem
  have hEK := ends_subset r K
  generalize hxdef : g (ends r K) = x at *
  generalize hEdef : ends r K = E at *
  -- disjoint neighbourhoods of the points of `E`
  obtain ⟨U, hU, hUd⟩ := hEfin.t2_separation
  have hUd' : ∀ s ∈ E, ∀ s' ∈ E, ∀ t, t ∈ U s → t ∈ U s' → s = s' := by
    intro s hs s' hs' t h1 h2
    by_contra hne
    exact disjoint_left.1 (hUd hs hs' hne) h1 h2
  obtain ⟨P, G, hPo, hGo, hxP, hPO, hKG, hPG⟩ := hr.exists_open_pair
    (C := connectedComponent x) isPreconnected_connectedComponent isClosed_connectedComponent hK
    mem_connectedComponent ((hU x).2.inter hO) ⟨(hU x).1, hxO⟩ hfirst
  obtain ⟨W, hWo, hEW, hW⟩ := mem_nhdsWithin.1
    (hg.1 E hEmem ((hU x).2.mem_nhds (by rw [hxdef]; exact (hU x).1)))
  obtain ⟨V', hV', hV'W⟩ := exists_family hWo hEW
  let V : X → Set X := fun s => {t | t ∈ U s ∧ t ∈ V' s ∧ (s = x → t ∈ P)}
  have hVo : ∀ s ∈ E, IsOpen (V s) := by
    intro s hs
    change IsOpen (U s ∩ (V' s ∩ {t | s = x → t ∈ P}))
    refine (hU s).2.inter ((hV' s hs).1.inter ?_)
    by_cases hsx : s = x
    · have : {t : X | s = x → t ∈ P} = P := by ext t; exact ⟨fun h => h hsx, fun h _ => h⟩
      rw [this]
      exact hPo
    · have : {t : X | s = x → t ∈ P} = univ := by
        ext t; exact ⟨fun _ => mem_univ t, fun _ h => absurd h hsx⟩
      rw [this]
      exact isOpen_univ
  have hVs : ∀ s ∈ E, s ∈ V s := fun s hs => ⟨(hU s).1, (hV' s hs).2, fun h => h ▸ hxP⟩
  have hVd : ∀ s ∈ E, ∀ s' ∈ E, ∀ t, t ∈ V s → t ∈ V s' → s = s' := fun s hs s' hs' t h1 h2 =>
    hUd' s hs s' hs' t h1.1 h2.1
  have hVP : V x ⊆ P := fun t ht => ht.2.2 rfl
  have hVO : V x ⊆ O := fun t ht => (hPO (hVP ht)).2
  -- (4) finite sets in the small neighbourhoods have values in `V x`
  have h3 : ∀ S : Set X, S.Finite → S ⊆ ⋃ s ∈ E, V s → (∀ s ∈ E, (S ∩ V s).Nonempty) →
      g S ∈ V x := by
    intro S hS hSV hSm
    have hSf : S ∈ finiteSets X := ⟨(hSm x hxE).mono inter_subset_left, hS⟩
    have hSW : S ∈ W := by
      refine hV'W S (hSV.trans (iUnion₂_mono fun s _ t ht => ht.2.1)) fun s hs => ?_
      exact (hSm s hs).mono (inter_subset_inter_right S fun t (ht : t ∈ V s) => ht.2.1)
    have h1 : g S ∈ U x := hW ⟨hSW, hSf⟩
    obtain ⟨s, hs, hsV⟩ := mem_iUnion₂.1 (hSV (hg.2 S hSf))
    have : s = x := hUd' s hs x hxE _ hsV.1 h1
    exact this ▸ hsV
  -- the neighbourhood of `K`
  let I : Set X := ⋃ a ∈ E, ⋃ b ∈ {b | b ∈ E ∧ b ∈ connectedComponent a}, {t | r a t} ∩ {t | r t b}
  have hIo : IsOpen I := isOpen_biUnion fun a _ => isOpen_biUnion fun b _ =>
    (hr.isOpen_gt a).inter (hr.isOpen_lt b)
  have hI : ∀ t ∈ I, ∃ a ∈ E, ∃ b ∈ E, b ∈ connectedComponent a ∧ r a t ∧ r t b := by
    intro t ht
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 ht
    obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
    exact ⟨a, ha, b, hb.1, hb.2, h.1, h.2⟩
  let N : Set (Set X) := {S | S ⊆ (⋃ s ∈ E, V s) ∪ I} ∩
    ({S | S ⊆ G ∪ (connectedComponent x)ᶜ} ∩ ⋂ s ∈ E, {S | (S ∩ V s).Nonempty})
  have hVE : ∀ s ∈ E, s ∈ ⋃ s ∈ E, V s := fun s hs => mem_iUnion₂.2 ⟨s, hs, hVs s hs⟩
  refine ⟨N, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact ((isOpen_biUnion hVo).union hIo).powerset_vietoris
    · exact (hGo.union isClosed_connectedComponent.isOpen_compl).powerset_vietoris
    · exact hEfin.isOpen_biInter fun s hs =>
        TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hVo s hs)
  · intro t ht
    by_cases htE : t ∈ E
    · exact Or.inl (hVE t htE)
    · rw [← hEdef] at htE
      obtain ⟨a, ha, b, hb, haC, hbC, hat, htb⟩ := exists_ends_around hr hK ht htE
      rw [hEdef] at ha hb
      refine Or.inr (mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨b, ⟨hb, ?_⟩, hat, htb⟩⟩)
      rwa [← connectedComponent_eq haC]
  · intro t ht
    by_cases htC : t ∈ connectedComponent x
    · exact Or.inl (hKG t ht htC)
    · exact Or.inr htC
  · exact mem_iInter₂.2 fun s hs => ⟨s, hEK hs, hVs s hs⟩
  -- (2) by induction on the number of points outside the small neighbourhoods
  have hmain : ∀ n : ℕ, ∀ S ∈ N, S.Finite → (S \ ⋃ s ∈ E, V s).ncard = n → g S ∈ O := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S ⟨hS1, hS2, hS3⟩ hSfin hcard
    have hS3' : ∀ s ∈ E, (S ∩ V s).Nonempty := fun s hs => mem_iInter₂.1 hS3 s hs
    -- removing a point outside the small neighbourhoods
    have hRm : ∀ q, q ∉ ⋃ s ∈ E, V s → ∀ s ∈ E, ((S \ {q}) ∩ V s).Nonempty := by
      intro q hq s hs
      obtain ⟨t, htS, htV⟩ := hS3' s hs
      refine ⟨t, ⟨htS, ?_⟩, htV⟩
      rintro rfl
      exact hq (mem_iUnion₂.2 ⟨s, hs, htV⟩)
    -- the points between two points of `E`
    have hbetw : ∀ q ∈ S, q ∉ ⋃ s ∈ E, V s → ∃ a ∈ E, ∃ b ∈ E, b ∈ connectedComponent a ∧
        q ∈ connectedComponent a ∧ r a q ∧ r q b := by
      intro q hqS hqV
      obtain ⟨a, ha, b, hb, hbC, haq, hqb⟩ := hI q ((hS1 hqS).resolve_left hqV)
      refine ⟨a, ha, b, hb, hbC, ?_, haq, hqb⟩
      by_contra hqC
      rcases hr.all_or_all isPreconnected_connectedComponent hqC with h | h
      · exact hr.asymm haq (h a mem_connectedComponent)
      · exact hr.asymm hqb (h b hbC)
    by_cases h1 : ∃ q ∈ S, q ∉ (⋃ s ∈ E, V s) ∧ q ≠ g S
    · -- Case 1: move or remove a point which is not the value
      obtain ⟨q, hqS, hqV, hqg⟩ := h1
      obtain ⟨a, haE, b, hbE, hbC, hqC, haq, hqb⟩ := hbetw q hqS hqV
      have hins : insert q (S \ {q}) = S := insert_sdiff_self_of_mem hqS
      have hRfin : (S \ {q}).Finite := hSfin.subset sdiff_subset
      have hqR : q ∉ S \ {q} := fun h => h.2 rfl
      have hgq : g (insert q (S \ {q})) ≠ q := by rw [hins]; exact hqg.symm
      -- the induction step for `insert e (S \ {q})` with `e ∈ E`, and for `S \ {q}`
      have hstep : ∀ S' : Set X, S \ {q} ⊆ S' → S' ⊆ (S \ {q}) ∪ E → g S' = g S → g S ∈ O := by
        intro S' h1 h2 h3
        have hS'fin : S'.Finite := (hRfin.union hEfin).subset h2
        rw [← h3]
        refine ih (S' \ ⋃ s ∈ E, V s).ncard ?_ S' ⟨?_, ?_, ?_⟩ hS'fin rfl
        · rw [← hcard]
          refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (hSfin.subset sdiff_subset)
          · rintro t ⟨ht, htV⟩
            rcases h2 ht with h | h
            · exact ⟨h.1, htV⟩
            · exact absurd (hVE t h) htV
          · intro h
            have hq := h ⟨hqS, hqV⟩
            rcases h2 hq.1 with h | h
            · exact hqR h
            · exact hqV (hVE q h)
        · intro t ht
          rcases h2 ht with h | h
          · exact hS1 h.1
          · exact Or.inl (hVE t h)
        · intro t ht
          rcases h2 ht with h | h
          · exact hS2 h.1
          · by_cases htC : t ∈ connectedComponent x
            · exact Or.inl (hKG t (hEK h) htC)
            · exact Or.inr htC
        · exact mem_iInter₂.2 fun s hs => (hRm q hqV s hs).mono (inter_subset_inter_left _ h1)
      have hE' : ∀ e ∈ E, insert e (S \ {q}) ⊆ (S \ {q}) ∪ E := by
        rintro e he t (rfl | ht)
        · exact Or.inr he
        · exact Or.inl ht
      by_cases hbefore : ∃ s ∈ S \ {q}, s ∈ connectedComponent a ∧ r s q
      · by_cases hafter : ∃ s ∈ S \ {q}, s ∈ connectedComponent a ∧ r q s
        · obtain ⟨s, hsR, hsC, hsq⟩ := hbefore
          obtain ⟨s', hs'R, hs'C, hqs'⟩ := hafter
          refine hstep (S \ {q}) Subset.rfl subset_union_left ?_
          have := insert_between hg hr hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hsR hs'R hsC hs'C hqC hsq hqs'
          rw [hins] at this
          exact this.symm
        · refine hstep (insert b (S \ {q})) (subset_insert _ _) (hE' b hbE) ?_
          have := (move hg hr.swap hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hbC hqC hqb hqR
            fun t htR htC _ h => hafter ⟨t, htR, htC, h⟩).2 hgq
          rwa [hins] at this
      · refine hstep (insert a (S \ {q})) (subset_insert _ _) (hE' a haE) ?_
        have := (move hg hr hRfin (C := connectedComponent a)
          isPreconnected_connectedComponent mem_connectedComponent hqC haq hqR
          fun t htR htC _ h => hbefore ⟨t, htR, htC, h⟩).2 hgq
        rwa [hins] at this
    · push Not at h1
      by_cases h2 : S ⊆ ⋃ s ∈ E, V s
      · exact hVO (h3 S hSfin h2 hS3')
      -- Case 2: the value is the only point outside the small neighbourhoods
      obtain ⟨w, hwS, hwV⟩ := not_subset.1 h2
      have hwg : w = g S := h1 w hwS hwV
      obtain ⟨a, haE, b, hbE, hbC, hwC, haw, hwb⟩ := hbetw w hwS hwV
      have hins : insert w (S \ {w}) = S := insert_sdiff_self_of_mem hwS
      have hRfin : (S \ {w}).Finite := hSfin.subset sdiff_subset
      have hwR : w ∉ S \ {w} := fun h => h.2 rfl
      have hgw : g (insert w (S \ {w})) = w := by rw [hins]; exact hwg.symm
      have hRV : S \ {w} ⊆ ⋃ s ∈ E, V s := by
        rintro t ⟨htS, htw⟩
        by_contra htV
        exact htw ((h1 t htS htV).trans hwg.symm)
      have hRmeet := hRm w hwV
      have hRne : (S \ {w}).Nonempty := (hRmeet x hxE).mono inter_subset_left
      -- a value at a point of `E` must be `x`
      have hval : ∀ e ∈ E, g (insert e (S \ {w})) = e → e = x := by
        intro e he hge
        have h4 : g (insert e (S \ {w})) ∈ V x := by
          refine h3 _ (hRfin.insert e) (insert_subset (hVE e he) hRV) fun s hs => ?_
          exact (hRmeet s hs).mono (inter_subset_inter_left _ (subset_insert _ _))
        rw [hge] at h4
        exact hVd e he x hxE e (hVs e he) h4
      by_cases hbefore : ∃ s ∈ S \ {w}, s ∈ connectedComponent a ∧ r s w
      · by_cases hafter : ∃ s ∈ S \ {w}, s ∈ connectedComponent a ∧ r w s
        · exfalso
          obtain ⟨s, hsR, hsC, hsw⟩ := hbefore
          obtain ⟨s', hs'R, hs'C, hws'⟩ := hafter
          have h5 := insert_between hg hr hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hsR hs'R hsC hs'C hwC hsw hws'
          have h6 := hg.2 _ ⟨hRne, hRfin⟩
          rw [← h5, hgw] at h6
          exact hwR h6
        · -- then `b = x`, which is impossible because `a` lies before `b`
          exfalso
          have hbx : b = x := hval b hbE ((move hg hr.swap hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hbC hwC hwb hwR
            fun t htR htC _ h => hafter ⟨t, htR, htC, h⟩).1 hgw)
          have hab : r a b := hr.trans isPreconnected_connectedComponent
            mem_connectedComponent hwC haw hwb
          have haCx : a ∈ connectedComponent x := by
            rw [← hbx, ← connectedComponent_eq hbC]
            exact mem_connectedComponent
          rcases hfirst a (hEK haE) haCx with h | h
          · exact hr.ne hab (h.trans hbx.symm)
          · exact hr.asymm hab (hbx ▸ h)
      · have hax : a = x := hval a haE ((move hg hr hRfin (C := connectedComponent a)
          isPreconnected_connectedComponent mem_connectedComponent hwC haw hwR
          fun t htR htC _ h => hbefore ⟨t, htR, htC, h⟩).1 hgw)
        by_cases hafter : ∃ s ∈ S \ {w}, s ∈ connectedComponent a ∧ r w s
        · -- the first point `q` after `w` is the value on `S \ {w}`
          obtain ⟨q, ⟨hqR, hqC, hwq⟩, hqfirst⟩ := hr.exists_first_finite
            (C := connectedComponent a) isPreconnected_connectedComponent
            (F := {t | t ∈ S \ {w} ∧ t ∈ connectedComponent a ∧ r w t})
            (hRfin.subset fun t ht => ht.1) (fun t ht => ht.2.1) hafter
          have h6 := (move hg hr.swap hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hqC hwC hwq hwR fun t htR htC h7 h8 => by
              rcases hqfirst t ⟨htR, htC, h8⟩ with rfl | h
              · exact hr.irrefl _ h7
              · exact hr.asymm h7 h).1 hgw
          rw [insert_eq_of_mem hqR] at h6
          have hqV : q ∈ V x := by
            have := h3 _ hRfin hRV hRmeet
            rwa [h6] at this
          have hwG : w ∈ G := (hS2 hwS).resolve_right fun h => h (hax ▸ hwC)
          rw [← hwg]
          exact (hPG w (hax ▸ hwC) hwG q (hax ▸ hqC) (hVP hqV) hwq).2
        · exfalso
          have hbx : b = x := hval b hbE ((move hg hr.swap hRfin (C := connectedComponent a)
            isPreconnected_connectedComponent hbC hwC hwb hwR
            fun t htR htC _ h => hafter ⟨t, htR, htC, h⟩).1 hgw)
          rw [hbx, ← hax] at hwb
          exact hr.asymm haw hwb
  exact fun S hSN hSfin => hmain _ S hSN hSfin rfl

/-- The converse half of Theorem 1. -/
theorem selectionsExtend_compact [T2Space X] (h : HasSelection (finiteSets X))
    (hfin : ∀ K : Set X, IsCompact K → (connectedComponent '' K).Finite) :
    SelectionsExtend (finiteSets X) (compactFamily X) := by
  refine ⟨h, fun g hg => ?_⟩
  have hr : IsOpenTournament (rel g) := isOpenTournament_rel pair_mem_finiteSets hg
  have hEfin : ∀ K, IsCompact K → (ends (rel g) K).Finite := fun K hK =>
    finite_ends hr (hfin K hK)
  have hEne : ∀ K, IsCompact K → K.Nonempty → (ends (rel g) K).Nonempty := by
    rintro K hK ⟨t, ht⟩
    obtain ⟨a, ha, -⟩ := exists_first_end hr hK ht
    exact ⟨a, ha⟩
  refine ⟨fun K => g (ends (rel g) K), ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    have hxE := hg.2 _ ⟨hEne K hK.2 hK.1, hEfin K hK.2⟩
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO hxO
    obtain ⟨N, hNo, hKN, hN⟩ : ∃ N : Set (Set X), IsOpen N ∧ K ∈ N ∧
        ∀ S ∈ N, S.Finite → g S ∈ O := by
      rcases hxE.2 with h1 | h1
      · exact exists_nhds hg hr hK.2 (hEfin K hK.2) (hEne K hK.2 hK.1) hO hxO h1
      · have h2 := exists_nhds hg hr.swap (O := O) hK.2 (by rw [ends_swap]; exact hEfin K hK.2)
          (by rw [ends_swap]; exact hEne K hK.2 hK.1) hO (by rw [ends_swap]; exact hxO)
          (by rw [ends_swap]; exact h1)
        exact h2
    refine mem_nhdsWithin.2 ⟨N, hNo, hKN, ?_⟩
    rintro K' ⟨hK'N, hK'⟩
    obtain ⟨F, hFK, hF, hFN⟩ := exists_finite_subset hNo hK'N
    have hE' := hEfin K' hK'.2
    have hS : F ∪ ends (rel g) K' ⊆ K' := union_subset hFK (ends_subset _ _)
    have h1 := hN _ (hFN _ subset_union_left hS) (hF.union hE')
    rwa [value_eq_ends hg hr hK'.2 hE' (hF.union hE') subset_union_right hS] at h1
  · intro K hK
    exact ends_subset _ _ (hg.2 _ ⟨hEne K hK.2 hK.1, hEfin K hK.2⟩)
  · intro S hS
    exact (value_eq_ends hg hr hS.2.isCompact (hEfin S hS.2.isCompact) hS.2 (ends_subset _ _)
      Subset.rfl).symm

end

/-! ## First points, clopen partitions and closed sets (Sections 5 and 6 of the written proof) -/

section
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

/-- On the finite subsets of a connected set the first point is a continuous selection. -/
theorem exists_first_selection [Nonempty X] [T2Space X] {r : X → X → Prop}
    (hr : IsOpenTournament r) {C : Set X} (hC : IsPreconnected C) (hCc : IsClosed C) :
    ∃ μ : Set X → X, ContinuousOn μ {S | S ∈ finiteSets X ∧ S ⊆ C} ∧
      ∀ S, S ∈ finiteSets X → S ⊆ C → μ S ∈ S ∧ ∀ t ∈ S, t = μ S ∨ r (μ S) t := by
  have h : ∀ S : Set X, ∃ m, S ∈ finiteSets X → S ⊆ C → m ∈ S ∧ ∀ t ∈ S, t = m ∨ r m t := by
    intro S
    by_cases hS : S ∈ finiteSets X ∧ S ⊆ C
    · obtain ⟨m, hm, hmin⟩ := hr.exists_first_finite hC hS.1.2 hS.2 hS.1.1
      exact ⟨m, fun _ _ => ⟨hm, hmin⟩⟩
    · exact ⟨Classical.arbitrary X, fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose μ hμ using h
  refine ⟨μ, ?_, hμ⟩
  rintro S ⟨hS, hSC⟩
  obtain ⟨hmS, hmin⟩ := hμ S hS hSC
  rw [ContinuousWithinAt, tendsto_nhds]
  intro O hO hmO
  obtain ⟨P, G, hPo, hGo, hmP, hPO, hSG, hPG⟩ := hr.exists_open_pair hC hCc hS.2.isCompact
    (hSC hmS) hO hmO fun t ht _ => hmin t ht
  refine mem_nhdsWithin.2 ⟨G.powerset ∩ {T | (T ∩ P).Nonempty}, hGo.powerset_vietoris.inter
    (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hPo),
    ⟨fun t ht => hSG t ht (hSC ht), _, hmS, hmP⟩, ?_⟩
  rintro T ⟨⟨hTG, q, hqT, hqP⟩, hT, hTC⟩
  obtain ⟨hmT, hminT⟩ := hμ T hT hTC
  rcases hminT q hqT with h | h
  · exact hPO (h ▸ hqP)
  · exact hPG _ (hTC hmT) (hTG hmT) q (hTC hqT) hqP h

/-- Continuous selections on the finite subsets of the members of a clopen partition give one on
all finite sets. The partition is given by the fibres of a locally constant map. -/
theorem hasSelection_of_locallyConstant [Nonempty X] {I : Type*} {p : X → I}
    (hp : IsLocallyConstant p)
    (h : ∀ x, ∃ μ : Set X → X, ContinuousOn μ {S | S ∈ finiteSets X ∧ S ⊆ p ⁻¹' {p x}} ∧
      ∀ S, S ∈ finiteSets X → S ⊆ p ⁻¹' {p x} → μ S ∈ S) :
    HasSelection (finiteSets X) := by
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  choose μ hμc hμm using h
  have hmin : ∀ S : Set X, ∃ m, S ∈ finiteSets X → m ∈ S ∧ ∀ t ∈ S, p m ≤ p t := by
    intro S
    by_cases hS : S ∈ finiteSets X
    · obtain ⟨m, hm, h⟩ := S.exists_min_image p hS.2 hS.1
      exact ⟨m, fun _ => ⟨hm, h⟩⟩
    · exact ⟨Classical.arbitrary X, fun h => absurd h hS⟩
  choose m hm using hmin
  -- choose a point in every fibre
  let q : X → X := fun x => Function.invFun p (p x)
  have hq : ∀ x, p (q x) = p x := fun x => Function.invFun_eq ⟨x, rfl⟩
  have hqq : ∀ x y, p x = p y → q x = q y := fun x y h => congrArg (Function.invFun p) h
  have hfib : ∀ S ∈ finiteSets X, S ∩ p ⁻¹' {p (q (m S))} ∈ finiteSets X := fun S hS =>
    ⟨⟨m S, (hm S hS).1, (hq _).symm⟩, hS.2.subset inter_subset_left⟩
  refine ⟨fun S => μ (q (m S)) (S ∩ p ⁻¹' {p (q (m S))}), ?_, ?_⟩
  · intro S hS
    let N : Set (Set X) := (p ⁻¹' (p '' S)).powerset ∩ {T | (T ∩ p ⁻¹' {p (m S)}).Nonempty}
    have hNo : IsOpen N := (hp (p '' S)).powerset_vietoris.inter
      (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hp _))
    have hSN : S ∈ N := ⟨subset_preimage_image p S, m S, (hm S hS).1, rfl⟩
    have hqT : ∀ T ∈ finiteSets X ∩ N, q (m T) = q (m S) := by
      rintro T ⟨hT, hTS, t, htT, ht⟩
      refine hqq _ _ (le_antisymm ?_ ?_)
      · exact ((hm T hT).2 t htT).trans_eq ht
      · obtain ⟨s, hs, hsT⟩ := hTS (hm T hT).1
        exact hsT ▸ (hm S hS).2 s hs
    have h1 : ContinuousWithinAt (fun T => μ (q (m S)) (T ∩ p ⁻¹' {p (q (m S))}))
        (finiteSets X ∩ N) S := by
      refine ContinuousWithinAt.comp
        (t := {S' | S' ∈ finiteSets X ∧ S' ⊆ p ⁻¹' {p (q (m S))}})
        (hμc (q (m S)) _ ⟨hfib S hS, inter_subset_right⟩)
        (continuous_inter_clopen (hp.isClopen_fiber _)).continuousWithinAt ?_
      intro T hT
      exact ⟨hqT T hT ▸ hfib T hT.1, inter_subset_right⟩
    have h2 : ContinuousWithinAt (fun S => μ (q (m S)) (S ∩ p ⁻¹' {p (q (m S))}))
        (finiteSets X ∩ N) S :=
      h1.congr (fun T hT => by rw [hqT T hT]) rfl
    exact (continuousWithinAt_inter (hNo.mem_nhds hSN)).1 h2
  · intro S hS
    exact (hμm _ _ (hfib S hS) inter_subset_right).1

/-- A compact set meets only finitely many fibres of a locally constant map. -/
theorem finite_image_of_isCompact {I : Type*} {p : X → I} (hp : IsLocallyConstant p) {K : Set X}
    (hK : IsCompact K) : (p '' K).Finite := by
  obtain ⟨F, -, hF, hKF⟩ := hK.elim_finite_subcover_image (b := K) (c := fun x => p ⁻¹' {p x})
    (fun x _ => hp _) (fun x hx => mem_iUnion₂.2 ⟨x, hx, rfl⟩)
  refine (hF.image p).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKF hx)
  exact ⟨y, hy, (show p x = p y from hxy).symm⟩

/-- Intersecting with a clopen subspace is continuous in the Vietoris topology. -/
theorem continuous_preimage_val {P : Set X} (hP : IsClopen P) :
    Continuous fun S : Set X => ((↑) ⁻¹' S : Set P) := by
  have key : ∀ U : Set X, (fun S : Set X => ((↑) ⁻¹' S : Set P)) ⁻¹' ((↑) ⁻¹' U : Set P).powerset =
      (Pᶜ ∪ U).powerset := by
    intro U
    ext S
    constructor
    · intro h t ht
      by_cases htP : t ∈ P
      · exact Or.inr (h (show (⟨t, htP⟩ : P) ∈ ((↑) ⁻¹' S : Set P) from ht))
      · exact Or.inl htP
    · intro h t ht
      exact (h ht).resolve_left fun h' => h' t.2
  rw [TopologicalSpace.vietoris.continuous_iff]
  constructor
  · intro U hU
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    rw [key]
    exact (hP.compl.isOpen.union hU').powerset_vietoris
  · intro U hU
    obtain ⟨U', hU', rfl⟩ := isClosed_induced_iff.1 hU
    rw [key]
    exact (hP.compl.isClosed.union hU').powerset_vietoris

/-- If the continuous selections for the finite sets extend to the closed sets, then every nonempty
closed subset of a clopen connected set has a first point. -/
theorem exists_first_closed [T2Space X] (h : SelectionsExtend (finiteSets X) (closedFamily X))
    {r : X → X → Prop} (hr : IsOpenTournament r) {Q : Set X} (hQ : IsClopen Q)
    (hQc : IsPreconnected Q) {T : Set X} (hTQ : T ⊆ Q) (hT : IsClosed T) (hTne : T.Nonempty) :
    ∃ m ∈ T, ∀ t ∈ T, t = m ∨ r m t := by
  classical
  obtain ⟨⟨σ, hσ⟩, hext⟩ := h
  have : Nonempty X := ⟨σ ∅⟩
  obtain ⟨μ, hμc, hμ⟩ := exists_first_selection hr hQc hQ.1
  -- the selection which takes the first point of `S ∩ Q` if `S` meets `Q`
  let g : Set X → X := fun S => if (S ∩ Q).Nonempty then μ (S ∩ Q) else σ S
  have hg₁ : ∀ S, (S ∩ Q).Nonempty → g S = μ (S ∩ Q) := fun S hS => ite_eq_left hS
  have hg₂ : ∀ S, ¬ (S ∩ Q).Nonempty → g S = σ S := fun S hS => ite_eq_right hS
  have hfib : ∀ S ∈ finiteSets X, (S ∩ Q).Nonempty → S ∩ Q ∈ finiteSets X := fun S hS h =>
    ⟨h, hS.2.subset inter_subset_left⟩
  have hg : IsSelection (finiteSets X) g := by
    refine ⟨?_, ?_⟩
    · intro S hS
      by_cases hSQ : (S ∩ Q).Nonempty
      · have h1 : ContinuousWithinAt (fun S => μ (S ∩ Q))
            (finiteSets X ∩ {S | (S ∩ Q).Nonempty}) S :=
          ContinuousWithinAt.comp (t := {S | S ∈ finiteSets X ∧ S ⊆ Q})
            (hμc _ ⟨hfib S hS hSQ, inter_subset_right⟩)
            (continuous_inter_clopen hQ).continuousWithinAt
            (fun S' hS' => ⟨hfib S' hS'.1 hS'.2, inter_subset_right⟩)
        have h2 : ContinuousWithinAt g (finiteSets X ∩ {S | (S ∩ Q).Nonempty}) S :=
          h1.congr (fun T hT => hg₁ T hT.2) (hg₁ S hSQ)
        exact (continuousWithinAt_inter
          ((TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hQ.2).mem_nhds hSQ)).1 h2
      · have h1 : ContinuousWithinAt σ (finiteSets X ∩ {S | (S ∩ Q).Nonempty}ᶜ) S :=
          (hσ.1 S hS).mono inter_subset_left
        have h2 : ContinuousWithinAt g (finiteSets X ∩ {S | (S ∩ Q).Nonempty}ᶜ) S :=
          h1.congr (fun T hT => hg₂ T hT.2) (hg₂ S hSQ)
        exact (continuousWithinAt_inter
          ((TopologicalSpace.vietoris.isClosed_inter_nonempty_of_isClosed
            hQ.1).isOpen_compl.mem_nhds hSQ)).1 h2
    · intro S hS
      by_cases hSQ : (S ∩ Q).Nonempty
      · rw [hg₁ S hSQ]
        exact (hμ _ (hfib S hS hSQ) inter_subset_right).1.1
      · rw [hg₂ S hSQ]
        exact hσ.2 S hS
  obtain ⟨f, hf, hfg⟩ := hext g hg
  have hTmem : T ∈ closedFamily X := ⟨hTne, hT⟩
  refine ⟨f T, hf.2 T hTmem, fun t ht => ?_⟩
  by_contra hcon
  push Not at hcon
  have htf : r t (f T) := (hr.total hcon.1).resolve_right hcon.2
  obtain ⟨N, hNo, hTN, hN⟩ := mem_nhdsWithin.1 (hf.1 T hTmem ((hr.isOpen_gt t).mem_nhds htf))
  obtain ⟨F, hFT, hF, hFN⟩ := exists_finite_subset hNo hTN
  have hST : insert t F ⊆ T := insert_subset ht hFT
  have hS : insert t F ∈ finiteSets X := ⟨insert_nonempty _ _, hF.insert t⟩
  have h1 : r t (f (insert t F)) :=
    hN ⟨hFN _ (subset_insert _ _) hST, hS.1, hS.2.isClosed⟩
  have hSQ : insert t F ∩ Q = insert t F := inter_eq_left.2 (hST.trans hTQ)
  rw [hfg hS, hg₁ _ (by rw [hSQ]; exact hS.1), hSQ] at h1
  rcases (hμ _ hS (hST.trans hTQ)).2 t (mem_insert _ _) with h2 | h2
  · exact hr.ne h1 h2
  · exact hr.asymm h1 h2

end

section
variable {X : Type*} [TopologicalSpace X]

open Topology in
/-- A closed connected set is compact if all its nonempty closed subsets have a first and a last
point. -/
theorem isCompact_of_first_last {r : X → X → Prop} (hr : IsOpenTournament r) {Q : Set X}
    (hQc : IsPreconnected Q) (hQ : IsClosed Q)
    (h1 : ∀ T ⊆ Q, IsClosed T → T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, t = m ∨ r m t)
    (h2 : ∀ T ⊆ Q, IsClosed T → T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, t = m ∨ r t m) :
    IsCompact Q := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝓕 h𝓕
  have hQ𝓕 : Q ∈ 𝓕 := Filter.le_principal_iff.1 h𝓕
  -- the points of `Q` which lie before almost all points
  let L : Set X := {t | t ∈ Q ∧ {s | s = t ∨ r t s} ∈ 𝓕}
  have hLQ : L ⊆ Q := fun t ht => ht.1
  have hclL : closure L ⊆ Q := closure_minimal hLQ hQ
  obtain ⟨a, haQ, ha⟩ := h1 Q Subset.rfl hQ (𝓕.nonempty_of_mem hQ𝓕)
  have haL : a ∈ L := ⟨haQ, Filter.mem_of_superset hQ𝓕 ha⟩
  obtain ⟨z, hzL, hz⟩ := h2 (closure L) hclL isClosed_closure ⟨a, subset_closure haL⟩
  have hzQ : z ∈ Q := hclL hzL
  refine ⟨z, hzQ, ?_⟩
  intro U' hU'
  obtain ⟨U, hUU', hU, hzU⟩ := mem_nhds_iff.1 hU'
  refine Filter.mem_of_superset ?_ hUU'
  by_contra hcon
  have hUc : Uᶜ ∈ 𝓕 := Ultrafilter.compl_mem_iff_notMem.2 hcon
  -- the part of `Q \ U` before `z` and the part after `z`
  have hsplit : (Q ∩ Uᶜ) ∩ {t | r z t}ᶜ ∪ (Q ∩ Uᶜ) ∩ {t | r t z}ᶜ ∈ 𝓕 := by
    refine Filter.mem_of_superset (Filter.inter_mem hQ𝓕 hUc) fun t ht => ?_
    by_cases h : r z t
    · exact Or.inr ⟨ht, hr.asymm h⟩
    · exact Or.inl ⟨ht, h⟩
  have hcl : IsClosed (Q ∩ Uᶜ) := hQ.inter hU.isClosed_compl
  rcases Ultrafilter.union_mem_iff.1 hsplit with h | h
  · obtain ⟨y, ⟨⟨hyQ, hyU⟩, hyz⟩, hy⟩ := h2 ((Q ∩ Uᶜ) ∩ {t | r z t}ᶜ) (fun t ht => ht.1.1)
      (hcl.inter (hr.isOpen_gt z).isClosed_compl) (𝓕.nonempty_of_mem h)
    have hyz' : r y z := (hr.total fun h : y = z => hyU (by rw [h]; exact hzU)).resolve_right hyz
    obtain ⟨t, hty, htQ, ht⟩ := mem_closure_iff.1 hzL _ (hr.isOpen_gt y) hyz'
    obtain ⟨s, hs, hst⟩ := 𝓕.nonempty_of_mem (Filter.inter_mem h ht)
    have hys : r y s := by
      rcases hst with rfl | hst
      · exact hty
      · exact hr.trans hQc hyQ htQ hty hst
    rcases hy s hs with h' | h'
    · exact hr.ne hys h'.symm
    · exact hr.asymm hys h'
  · obtain ⟨y, ⟨⟨hyQ, hyU⟩, hyz⟩, hy⟩ := h1 ((Q ∩ Uᶜ) ∩ {t | r t z}ᶜ) (fun t ht => ht.1.1)
      (hcl.inter (hr.isOpen_lt z).isClosed_compl) (𝓕.nonempty_of_mem h)
    have hzy : r z y := (hr.total fun h : z = y => hyU (by rw [← h]; exact hzU)).resolve_right hyz
    obtain ⟨t, htQ, hzt, hty⟩ := hr.exists_between hQc hzQ hyQ hzy
    have htL : {s | s = t ∨ r t s} ∉ 𝓕 := by
      intro ht
      rcases hz t (subset_closure ⟨htQ, ht⟩) with h' | h'
      · exact hr.ne hzt h'.symm
      · exact hr.asymm hzt h'
    obtain ⟨s, hs, hst⟩ := 𝓕.nonempty_of_mem
      (Filter.inter_mem h (Ultrafilter.compl_mem_iff_notMem.2 htL))
    have hst' : r s t :=
      (hr.total fun h => hst (Or.inl h)).resolve_right fun h => hst (Or.inr h)
    have hsy : r s y := hr.trans hQc hs.1.1 htQ hst' hty
    rcases hy s hs with h' | h'
    · exact hr.ne hsy h'
    · exact hr.asymm hsy h'

/-- If there are only finitely many quasi-components, they are clopen. -/
theorem isClopen_quasiComponent (hfin : (range (quasiComponent : X → Set X)).Finite) (x : X) :
    IsClopen (quasiComponent x) := by
  refine ⟨isClosed_quasiComponent x, ?_⟩
  have hcompl : (quasiComponent x)ᶜ =
      ⋃ Q ∈ range (quasiComponent : X → Set X) \ {quasiComponent x}, Q := by
    ext y
    constructor
    · intro hy
      refine mem_iUnion₂.2 ⟨quasiComponent y, ⟨mem_range_self y, fun hxy => hy ?_⟩,
        mem_quasiComponent_self y⟩
      exact (mem_singleton_iff.1 hxy) ▸ mem_quasiComponent_self y
    · intro hy hyx
      obtain ⟨Q, ⟨⟨z, rfl⟩, hz⟩, hyz⟩ := mem_iUnion₂.1 hy
      exact hz (mem_singleton_iff.2 ((quasiComponent_eq hyz).symm.trans (quasiComponent_eq hyx)))
  rw [← isClosed_compl_iff, hcompl]
  refine hfin.sdiff.isClosed_biUnion ?_
  rintro Q ⟨⟨z, rfl⟩, -⟩
  exact isClosed_quasiComponent z

end

end SelectionExtension

open SelectionExtension

variable {X : Type*} [TopologicalSpace X]

/-! ## The two theorems -/

/-- **Theorem 1.** Every continuous selection for the finite sets extends to the compact sets if
and only if every compact set meets only finitely many components. -/
theorem selectionsExtend_compact_iff [T2Space X] :
    SelectionsExtend (finiteSets X) (compactFamily X) ↔
      HasSelection (finiteSets X) ∧
        ∀ K : Set X, IsCompact K → (connectedComponent '' K).Finite := by
  refine ⟨fun h => ⟨h.1, fun K hK => ?_⟩, fun h => selectionsExtend_compact h.1 h.2⟩
  obtain ⟨g, hg⟩ := h.1
  have hr := isOpenTournament_rel pair_mem_finiteSets hg
  rw [← hr.quasiComponent_eq_connectedComponent]
  exact finite_quasiComponents_of_isCompact h hK

/-- **Theorem 2.** Every continuous selection for the finite sets extends to the closed sets if and
only if the space is compact and has only finitely many components. -/
theorem selectionsExtend_closed_iff [T2Space X] :
    SelectionsExtend (finiteSets X) (closedFamily X) ↔
      HasSelection (finiteSets X) ∧ CompactSpace X ∧
        (range (connectedComponent : X → Set X)).Finite := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.1
    have hr := isOpenTournament_rel pair_mem_finiteSets hg
    have hfin := finite_quasiComponents h
    refine ⟨h.1, ⟨?_⟩, by rwa [← hr.quasiComponent_eq_connectedComponent]⟩
    have hcomp : ∀ Q ∈ range (quasiComponent : X → Set X), IsCompact Q := by
      rintro Q ⟨x, rfl⟩
      have hQ := isClopen_quasiComponent hfin x
      have hQc := hr.isPreconnected_quasiComponent x
      exact isCompact_of_first_last hr hQc hQ.1
        (fun T hT hTc hTn => exists_first_closed h hr hQ hQc hT hTc hTn)
        (fun T hT hTc hTn => exists_first_closed h hr.swap hQ hQc hT hTc hTn)
    have huniv : (univ : Set X) = ⋃ Q ∈ range (quasiComponent : X → Set X), Q :=
      (eq_univ_of_forall fun x => mem_iUnion₂.2
        ⟨quasiComponent x, mem_range_self x, mem_quasiComponent_self x⟩).symm
    rw [huniv]
    exact hfin.isCompact_biUnion hcomp
  · rintro ⟨h, hX, hfin⟩
    have hEq : closedFamily X = compactFamily X := by
      ext S
      exact and_congr_right fun _ => ⟨fun h => h.isCompact, fun h => h.isClosed⟩
    rw [hEq]
    exact selectionsExtend_compact h fun K _ => hfin.subset (image_subset_range _ _)

/-! ## Questions 36-42 of Gutev's paper -/

/-- Question 36: a locally connected space with a continuous weak selection has property (5.1). -/
theorem question_36 [T2Space X] [LocallyConnectedSpace X] (h : HasSelection (finiteFamily X 2)) :
    SelectionsExtend (finiteSets X) (compactFamily X) := by
  obtain ⟨σ, hσ⟩ := h
  have : Nonempty X := ⟨σ ∅⟩
  have hpair : ∀ x y : X, ({x, y} : Set X).encard ≤ (2 : ℕ) := fun x y =>
    (encard_insert_le {y} x).trans (by rw [encard_singleton]; norm_num)
  have hr : IsOpenTournament (rel σ) :=
    isOpenTournament_rel (D := finiteFamily X 2)
      (fun x y => ⟨insert_nonempty _ _, hpair x y⟩) hσ
  have hp : IsLocallyConstant (connectedComponent : X → Set X) := by
    rw [IsLocallyConstant.iff_exists_open]
    exact fun x => ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent,
      fun y hy => (connectedComponent_eq hy).symm⟩
  refine selectionsExtend_compact (hasSelection_of_locallyConstant hp fun x => ?_)
    fun K hK => finite_image_of_isCompact hp hK
  have hfib : connectedComponent ⁻¹' {connectedComponent x} = connectedComponent x := by
    ext y
    exact ⟨fun h => (show connectedComponent y = connectedComponent x from h) ▸
      mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
  obtain ⟨μ, hμc, hμ⟩ := exists_first_selection hr (C := connectedComponent x)
    isPreconnected_connectedComponent isClosed_connectedComponent
  rw [hfib]
  exact ⟨μ, hμc, fun S hS hSC => (hμ S hS hSC).1⟩

/-- Question 37: if `X` has a partition into clopen sets with property (5.1), then `X` has property
(5.1). -/
theorem question_37 [T2Space X] [Nonempty X] {𝒜 : Set (Set X)} (h𝒜 : Setoid.IsPartition 𝒜)
    (hclopen : ∀ P ∈ 𝒜, IsClopen P)
    (h : ∀ P ∈ 𝒜, SelectionsExtend (finiteSets P) (compactFamily P)) :
    SelectionsExtend (finiteSets X) (compactFamily X) := by
  choose part hpart huniq using h𝒜.2
  have hmem : ∀ x, part x ∈ 𝒜 := fun x => (hpart x).1
  have hself : ∀ x, x ∈ part x := fun x => (hpart x).2
  have heq : ∀ {x y}, y ∈ part x → part y = part x := fun {x y} hy =>
    (huniq y (part x) ⟨hmem x, hy⟩).symm
  have hp : IsLocallyConstant part := by
    rw [IsLocallyConstant.iff_exists_open]
    exact fun x => ⟨part x, (hclopen _ (hmem x)).2, hself x, fun y hy => heq hy⟩
  have hfib : ∀ x, part ⁻¹' {part x} = part x := by
    intro x
    ext y
    exact ⟨fun h => (show part y = part x from h) ▸ hself y, fun h => heq h⟩
  refine selectionsExtend_compact (hasSelection_of_locallyConstant hp fun x => ?_) fun K hK => ?_
  · -- the selection of the member `part x`
    obtain ⟨σ, hσ⟩ := (h _ (hmem x)).1
    rw [hfib]
    have hmaps : ∀ S : Set X, S ∈ finiteSets X → S ⊆ part x →
        ((↑) ⁻¹' S : Set (part x)) ∈ finiteSets (part x) := by
      rintro S ⟨⟨s, hs⟩, hSfin⟩ hSx
      exact ⟨⟨⟨s, hSx hs⟩, hs⟩, hSfin.preimage Subtype.val_injective.injOn⟩
    refine ⟨fun S => (σ ((↑) ⁻¹' S : Set (part x)) : X), ?_, ?_⟩
    · let _ := TopologicalSpace.vietoris X
      let _ := TopologicalSpace.vietoris (part x)
      exact continuous_subtype_val.comp_continuousOn
        (hσ.1.comp (continuous_preimage_val (hclopen _ (hmem x))).continuousOn
          fun S hS => hmaps S hS.1 hS.2)
    · exact fun S hS hSx => hσ.2 _ (hmaps S hS hSx)
  · -- a compact set meets finitely many components of finitely many members
    have hfin := finite_image_of_isCompact hp hK
    have hcover : connectedComponent '' K ⊆ ⋃ P ∈ part '' K, connectedComponent '' (K ∩ P) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion₂.2 ⟨part x, mem_image_of_mem _ hx, x, ⟨hx, hself x⟩, rfl⟩
    refine (hfin.biUnion ?_).subset hcover
    rintro _ ⟨x, -, rfl⟩
    have hP := hclopen _ (hmem x)
    have hK' : IsCompact ((↑) ⁻¹' K : Set (part x)) :=
      hP.1.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have h1 := ((selectionsExtend_compact_iff.1 (h _ (hmem x))).2 _ hK').image
      fun Q : Set (part x) => ⋃ y ∈ Q, connectedComponent (y : X)
    refine h1.subset ?_
    rintro _ ⟨y, ⟨hyK, hyP⟩, rfl⟩
    refine ⟨connectedComponent (⟨y, hyP⟩ : part x), ⟨⟨y, hyP⟩, hyK, rfl⟩, ?_⟩
    refine Subset.antisymm (iUnion₂_subset fun z hz => ?_) ?_
    · have h2 : (z : X) ∈ connectedComponent y :=
        continuous_subtype_val.image_connectedComponent_subset (⟨y, hyP⟩ : part x)
          (mem_image_of_mem _ hz)
      rw [connectedComponent_eq h2]
    · exact fun z hz => mem_iUnion₂.2 ⟨⟨y, hyP⟩, mem_connectedComponent, hz⟩

/-- Question 39: in a totally disconnected space with property (5.1) the compact sets are finite. -/
theorem question_39 [T2Space X] [TotallySeparatedSpace X]
    (h : SelectionsExtend (finiteSets X) (compactFamily X)) :
    finiteSets X = compactFamily X := by
  ext K
  refine ⟨fun hK => ⟨hK.1, hK.2.isCompact⟩, fun hK => ⟨hK.1, ?_⟩⟩
  exact (finite_quasiComponents_of_isCompact h hK.2).of_finite_image quasiComponent_injective.injOn

open Filter Topology in
/-- Question 38: a first countable totally disconnected space with property (5.1) is discrete. -/
theorem question_38 [T2Space X] [TotallySeparatedSpace X] [FirstCountableTopology X]
    (h : SelectionsExtend (finiteSets X) (compactFamily X)) : DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  by_contra hp
  have hcl : p ∈ closure ({p}ᶜ : Set X) := (dense_compl_singleton_iff_not_open.2 hp) p
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hfin : (range u).Finite := by
    have hK : IsCompact (insert p (range u)) := hlim.isCompact_insert_range
    have hmem : insert p (range u) ∈ finiteSets X := by
      rw [question_39 h]
      exact ⟨insert_nonempty _ _, hK⟩
    exact hmem.2.subset (subset_insert _ _)
  have hpr : p ∉ range u := by
    rintro ⟨n, hn⟩
    exact hu n hn
  obtain ⟨n, hn⟩ := (hlim.eventually (hfin.isClosed.isOpen_compl.mem_nhds hpr)).exists
  exact hn (mem_range_self n)

/-- Question 40: a scattered space with property (5.3) is finite. -/
theorem question_40 [T2Space X] (hs : IsScattered X)
    (h : SelectionsExtend (finiteSets X) (closedFamily X)) : Finite X := by
  have hfin := finite_quasiComponents h
  -- every quasi-component is clopen and has an isolated point, so it is a point
  have hsing : ∀ x : X, quasiComponent x = {x} := by
    intro x
    obtain ⟨p, V, hV, hp⟩ := hs (quasiComponent x) ⟨x, mem_quasiComponent_self x⟩
    have hclopen : IsClopen ({p} : Set X) :=
      ⟨isClosed_singleton, hp ▸ hV.inter (isClopen_quasiComponent hfin x).2⟩
    have hpx : p ∈ quasiComponent x := (hp.symm ▸ mem_singleton p : p ∈ V ∩ quasiComponent x).2
    have hxp : x = p := quasiComponent_symm hpx {p} hclopen (mem_singleton p)
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_quasiComponent_self x))
    exact quasiComponent_subset (hxp ▸ hclopen) (mem_singleton x)
  have hinj : Function.Injective (quasiComponent : X → Set X) := by
    intro x y hxy
    rw [hsing, hsing] at hxy
    exact singleton_injective hxy
  exact (Set.finite_range_iff hinj).1 hfin

/-- Question 41: if `X` has property (5.3) and every continuous selection for the closed sets is a
zero-selection, then `X` is finite. -/
theorem question_41 [T2Space X] (h : SelectionsExtend (finiteSets X) (closedFamily X))
    (hz : ∀ f, IsSelection (closedFamily X) f → IsZeroSelection f) : Finite X := by
  obtain ⟨g, hg⟩ := h.1
  obtain ⟨f, hf, -⟩ := h.2 g hg
  refine question_40 (fun S hS => ?_) h
  obtain ⟨V, hV, hVS⟩ := hz f hf (closure S) ⟨hS.closure, isClosed_closure⟩
  refine ⟨f (closure S), V, hV, Subset.antisymm ?_ ?_⟩
  · exact hVS ▸ inter_subset_inter_right V subset_closure
  · have hmem : f (closure S) ∈ V ∩ closure S := hVS.symm ▸ mem_singleton _
    obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.1 hmem.2 V hV hmem.1
    have : y = f (closure S) := by
      have : y ∈ V ∩ closure S := ⟨hyV, subset_closure hyS⟩
      rwa [hVS] at this
    exact singleton_subset_iff.2 (this ▸ ⟨hyV, hyS⟩)

/-- Question 42: in a scattered space with property (5.3) every continuous selection for the closed
sets is a zero-selection. -/
theorem question_42 [T2Space X] (hs : IsScattered X)
    (h : SelectionsExtend (finiteSets X) (closedFamily X)) {f : Set X → X}
    (hf : IsSelection (closedFamily X) f) : IsZeroSelection f := by
  have hfin : Finite X := question_40 hs h
  have hdisc : DiscreteTopology X := inferInstance
  intro S hS
  exact ⟨{f S}, isOpen_discrete _, inter_eq_left.2 (singleton_subset_iff.2 (hf.2 S hS))⟩

/-! ## Axioms -/

#print axioms selectionsExtend_compact_iff
#print axioms selectionsExtend_closed_iff
#print axioms question_36
#print axioms question_37
#print axioms question_38
#print axioms question_39
#print axioms question_40
#print axioms question_41
#print axioms question_42
