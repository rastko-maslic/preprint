import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose

set_option autoImplicit false

/-!
# A lower bound for deterministic reductions in conditional probability estimation

This file is self-contained apart from the Mathlib imports above.
All main results lie in the Langford namespace. A short reading path is
SharedWitness (the counterexample), TwoStage (the guarantee), Conclusions
and Rate (quantitative bounds), JointReplay and JointBound (execution),
PrivateMask (the local test), and MatrixBound (the finite obstruction).
Timing treats two different scoring rules separately. The comments that
start with "Part" mark the components of this file.
-/

/- Part 1: Basic -/

/-!
Finite experiments for deterministic conditional probability estimation.
The column index Y is the original label. The row index X is a binary
feature. Neither index type has a fixed cardinality.
-/
noncomputable section
open Finset
namespace Langford

abbrev UnitVal := {r : ℝ // 0 ≤ r ∧ r ≤ 1}
abbrev Table (X : Type) := X → UnitVal
abbrev Policy (H X : Type) := List H → Table X

variable {Y X : Type}

noncomputable def LocalReads (f : Y → Table X → ℝ) (T : ℕ) : Prop :=
  ∀ u b, ∃ Q : Finset X, Q.card ≤ T ∧
    ∀ b' : Table X, (∀ x ∈ Q, b' x = b x) → f u b' = f u b

structure Channel (Y X : Type) [Fintype X] where
  A : X → Y → ℝ
  B : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ B x y
  le : ∀ x y, B x y ≤ A x y
  col : ∀ y, ∑ x, A x y = 1
  occupied : ∀ x, ∃ y, 0 < A x y

variable [Fintype Y] [Fintype X]

noncomputable def Interior (p : Y → ℝ) : Prop :=
  (∀ y, 0 < p y) ∧ ∑ y, p y = 1

namespace Channel
variable (M : Channel Y X)
noncomputable def mass (p : Y → ℝ) (x : X) : ℝ := ∑ y, M.A x y * p y
noncomputable def mean (p : Y → ℝ) (x : X) : ℝ := (∑ y, M.B x y * p y) / M.mass p x
noncomputable def g (p : Y → ℝ) (x : X) (y : Y) : ℝ := M.B x y - M.mean p x * M.A x y
noncomputable def score (p z : Y → ℝ) (x : X) : ℝ := (∑ y, M.g p x y * z y)^2 / M.mass p x

omit [Fintype Y] in
theorem A_nonneg (x : X) (y : Y) : 0 ≤ M.A x y :=
  le_trans (M.nonneg x y) (M.le x y)

theorem mass_pos {p : Y → ℝ} (hp : Interior p) (x : X) : 0 < M.mass p x := by
  obtain ⟨y, hy⟩ := M.occupied x
  exact Finset.sum_pos' (fun i _ => mul_nonneg (M.A_nonneg x i) (hp.1 i).le)
    ⟨y, mem_univ _, mul_pos hy (hp.1 y)⟩

theorem mean_bounds {p : Y → ℝ} (hp : Interior p) (x : X) :
    0 ≤ M.mean p x ∧ M.mean p x ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg (fun y _ => mul_nonneg (M.nonneg x y) (hp.1 y).le))
      (M.mass_pos hp x).le
  · apply (div_le_iff₀ (M.mass_pos hp x)).mpr
    rw [one_mul]
    exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (M.le x y) (hp.1 y).le)

noncomputable def bayes (p : Y → ℝ) (hp : Interior p) : Table X := fun x =>
  ⟨M.mean p x, M.mean_bounds hp x⟩
end Channel

noncomputable def Global (M : Channel Y X) (f : Y → Table X → ℝ) (C : ℝ) : Prop :=
  ∀ p : Y → ℝ, Interior p → ∀ b : Table X,
    ∑ u, p u * (f u b - p u)^2 ≤
      C * ∑ x, M.mass p x * ((b x : ℝ) - M.mean p x)^2

noncomputable def Fisher (M : Channel Y X) (C : ℝ) (T : ℕ) : Prop :=
  ∀ p : Y → ℝ, Interior p → ∀ (u : Y) (z : Y → ℝ), ∑ y, z y = 0 →
    ∃ Q : Finset X, Q.card ≤ T ∧ p u * (z u)^2 ≤ C * ∑ x ∈ Q, M.score p z x

end Langford
end

/- Part 2: Degree -/

noncomputable section
open Finset
namespace Langford

noncomputable def Degree {Y X : Type} [Fintype X] (M : Channel Y X) (T : ℕ) : Prop :=
  ∀ y, (Finset.univ.filter (fun x => 0 < M.A x y)).card ≤ T

namespace Channel
variable {Y X : Type} [Fintype Y] [Fintype X] (M : Channel Y X)

noncomputable def supp (x : X) : Finset Y := univ.filter (fun y => 0 < M.A x y)
noncomputable def size (x : X) : ℝ := (M.supp x).card

noncomputable def big (b : X → ℕ) (q : ℕ) : Finset X := univ.filter (fun x => b x ≤ q)
noncomputable def budget (b : X → ℕ) (q : ℕ) : ℝ := 1 + 2 * ((big b q).card : ℝ)
noncomputable def tail (b : X → ℕ) (q : ℕ) (y : Y) : ℝ :=
  ∑ x, if q < b x then (2:ℝ)^q / 2^(b x) * M.A x y else 0

structure Scales (T L : ℕ) (b : X → ℕ) : Prop where
  small : ∀ x, b x ≤ L
  width : ∀ x, M.size x * (4:ℝ)^(b x) ≤ (Fintype.card Y : ℝ)
  cap : ∀ q ∈ range L, budget b q ≤ (Fintype.card Y : ℝ) / 4
  total : ∑ q ∈ range L, budget b q / (4:ℝ)^q ≤ 18 * (T:ℝ)

end Channel
end Langford
end

/- Part 3: Selection -/

/-!
Transcript selection in a fresh invocation. Training can read the current
oracle arbitrarily often, including after its last emission. Only the number
of emissions is used in the selection argument.
-/
noncomputable section
open Finset
namespace Langford

variable {Y H X : Type}

/-- A well-founded training procedure. The labels can select different trees. -/
inductive Train (H X : Type) where
  | stop
  | emit (a : H) (next : Train H X)
  | read (x : X) (next : UnitVal → Train H X)

namespace Train

noncomputable def run : Train H X → Policy H X → List H → List H
  | .stop, _, h => h
  | .emit a next, o, h => next.run o (h ++ [a])
  | .read x next, o, h => (next (o h x)).run o h

theorem extends_history (P : Train H X) (o : Policy H X) (h : List H) :
    h <+: P.run o h := by
  induction P generalizing h with
  | stop => exact List.prefix_refl _
  | emit a next ih => exact (List.prefix_append h [a]).trans (ih _)
  | read x next ih => exact ih (o h x) h

/-- Agreement on the proper prefixes guarantees replay through the last
emission. A read at the terminal history can still trigger more emissions. -/
theorem run_prefix (P : Train H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ k : List H, k <+: P.run o h → k.length < (P.run o h).length → o' k = o k) :
    P.run o h <+: P.run o' h := by
  induction P generalizing h with
  | stop => exact List.prefix_refl _
  | emit a next ih => exact ih _ agree
  | read x next ih =>
    simp only [run] at agree ⊢
    have ext := (next (o h x)).extends_history o h
    by_cases lt : h.length < ((next (o h x)).run o h).length
    · rw [agree h ext lt]
      exact ih (o h x) h agree
    · rw [← ext.eq_of_length_le (Nat.le_of_not_gt lt)]
      exact (next (o' h x)).extends_history o' h

theorem causal (P : Y → Train H X) (y : Y) (o o' : Policy H X)
    (agree : ∀ h : List H, h <+: (P y).run o [] →
      h.length < ((P y).run o []).length → o' h = o h) :
    (P y).run o [] <+: (P y).run o' [] :=
  (P y).run_prefix o o' [] agree

end Train

/-- A decoder branches on its past answers and reads one fixed table. -/
inductive Decoder (X : Type) where
  | stop (a : UnitVal)
  | read (x : X) (next : UnitVal → Decoder X)

namespace Decoder

noncomputable def eval : Decoder X → Table X → UnitVal
  | .stop a, _ => a
  | .read x next, b => (next (b x)).eval b

noncomputable def reads : Decoder X → Table X → List X
  | .stop _, _ => []
  | .read x next, b => x :: (next (b x)).reads b

noncomputable def menu (d : Decoder X) (b : Table X) : Finset X := by
  classical
  exact (d.reads b).toFinset

theorem mem_menu (d : Decoder X) (b : Table X) (x : X) :
    x ∈ d.menu b ↔ x ∈ d.reads b := by
  classical
  simp [menu]

theorem menu_card_le (d : Decoder X) (b : Table X) :
    (d.menu b).card ≤ (d.reads b).length := by
  classical
  exact List.toFinset_card_le _

theorem replay (d : Decoder X) (b b' : Table X)
    (agree : ∀ x ∈ d.menu b, b' x = b x) : d.eval b' = d.eval b := by
  induction d with
  | stop => rfl
  | read x next ih =>
    simp only [mem_menu, reads, List.mem_cons] at agree
    simp only [eval, agree x (Or.inl rfl)]
    exact ih (b x) (fun z hz => agree z (Or.inr ((mem_menu _ _ _).mp hz)))

theorem localReads {T : ℕ} (d : Y → Decoder X)
    (bound : ∀ y b, ((d y).reads b).length ≤ T) :
    LocalReads (fun y b => ((d y).eval b : ℝ)) T := by
  intro y b
  refine ⟨(d y).menu b, ((d y).menu_card_le b).trans (bound y b), ?_⟩
  intro b' agree
  exact congrArg Subtype.val ((d y).replay b b' agree)

end Decoder

/-! A maximum over bounded natural-valued objectives, even on infinite domains. -/
private theorem bounded_max {A : Type} (f : A → ℕ) (P : A → Prop)
    (hex : ∃ x, P x) (N : ℕ) (bound : ∀ x, P x → f x ≤ N) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction N with
  | zero =>
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => (bound y hy).trans (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : ∃ x, P x ∧ f x = n + 1
    · obtain ⟨x, hx, hfx⟩ := h
      exact ⟨x, hx, fun y hy => (bound y hy).trans hfx.ge⟩
    · apply ih
      intro y hy
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound y hy) (fun eq => h ⟨y, hy, eq⟩))

private theorem select_length {T : ℕ} (s : Finset Y) (f : Y → ℕ)
    (bound : ∀ y, 0 < f y ∧ f y ≤ T) :
    ∃ (t : Finset Y) (l : ℕ), t ⊆ s ∧ s.card ≤ T * t.card ∧ ∀ y ∈ t, f y = l := by
  classical
  by_cases he : s = ∅
  · subst s
    exact ⟨∅, 0, by simp⟩
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let a := fun i => f i - 1
  let F := fun j => s.filter (fun i => a i = j)
  have ha (i : Y) : a i ∈ range T := by
    obtain ⟨hp, ht⟩ := bound i
    rw [mem_range]
    dsimp [a]
    omega
  obtain ⟨j, _, hmax⟩ := bounded_max (fun j => (F j).card) (fun j => j ∈ range T)
    ⟨a y, ha y⟩ s.card (fun j _ => card_le_card (filter_subset _ _))
  refine ⟨F j, j + 1, filter_subset _ _, ?_, ?_⟩
  · calc
      s.card = ∑ i ∈ range T, (F i).card :=
        card_eq_sum_card_fiberwise (f := a) (s := s) (t := range T) (fun i _ => ha i)
      _ ≤ ∑ _i ∈ range T, (F j).card := sum_le_sum hmax
      _ = T * (F j).card := by simp
  · intro i hi
    have heq : f i - 1 = j := (mem_filter.mp hi).2
    have hp := (bound i).1
    omega

/-- A single policy on every history shorter than the cutoff. All reads
at or beyond the cutoff use the supplied table. -/
noncomputable def tailPolicy (A : Policy H X) (l : ℕ) (b : Table X) : Policy H X :=
  fun h => if h.length < l then A h else b

theorem tailPolicy_at (A : Policy H X) (l : ℕ) (b : Table X) {h : List H}
    (eq : h.length = l) : tailPolicy A l b h = b := by
  simp only [tailPolicy, if_neg (Nat.not_lt.mpr eq.ge)]

variable [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- Select two common lengths and splice maximal continuations. Both the
selected histories and all earlier read tables are fixed before choosing b. -/
theorem select_paths_switch {T : ℕ} (run : Y → Policy H X → List H)
    (len : ∀ y o, 0 < (run y o).length ∧ (run y o).length ≤ T)
    (causal : ∀ y o o', (∀ h : List H, h <+: run y o →
      h.length < (run y o).length → o' h = o h) → run y o <+: run y o')
    (E : Policy H X) (inj : Function.Injective (fun y => run y E)) :
    ∃ (s : Finset Y) (g : Y → List H) (l : ℕ) (A : Policy H X),
      Fintype.card Y ≤ T^2 * s.card ∧ (∀ y ∈ s, (g y).length = l) ∧
      (∀ b : Table X, ∀ y ∈ s, run y (tailPolicy A l b) = g y) := by
  classical
  obtain ⟨s₁, j, _, hsize₁, hj⟩ :=
    select_length (univ : Finset Y) (fun y => (run y E).length) (fun y => len y E)
  let valid (y : Y) (o : Policy H X) := ∀ h : List H, h <+: run y E →
    h.length < (run y E).length → o h = E h
  have hm (y : Y) := bounded_max (fun o => (run y o).length) (valid y)
    ⟨E, fun _ _ _ => rfl⟩ T (fun o _ => (len y o).2)
  let O := fun y => Classical.choose (hm y)
  have hO (y : Y) : valid y (O y) := (Classical.choose_spec (hm y)).1
  let g := fun y => run y (O y)
  have ext (y : Y) : run y E <+: g y := causal y E (O y) (hO y)
  obtain ⟨s, l, hs, hsize, hl⟩ :=
    select_length s₁ (fun y => (g y).length) (fun y => len y (O y))
  let onPath (h : List H) := ∃ y ∈ s, run y E <+: h
  let A : Policy H X := fun h =>
    if h.length < j then E h
    else if p : onPath h then O (Classical.choose p) h else E h
  refine ⟨s, g, l, A, ?_, hl, ?_⟩
  · rw [card_univ] at hsize₁
    rw [pow_two, mul_assoc]
    exact hsize₁.trans (Nat.mul_le_mul_left T hsize)
  intro b y hy
  let o := tailPolicy A l b
  have hstart : (run y E).length = j := hj y (hs hy)
  have hfinal : (g y).length = l := hl y hy
  have hv : valid y o := by
    intro h _ lt
    have hlt : h.length < l := lt_of_lt_of_le lt ((ext y).length_le.trans hfinal.le)
    simp only [o, tailPolicy, A, if_pos hlt, if_pos (lt.trans_eq hstart)]
  have replay : g y <+: run y o := by
    apply causal y (O y) o
    intro h ph lt
    change h <+: g y at ph
    change h.length < (g y).length at lt
    by_cases early : h.length < j
    · have lt₀ : h.length < (run y E).length := early.trans_eq hstart.symm
      rw [hO y h (List.prefix_of_prefix_length_le ph (ext y) lt₀.le) lt₀]
      simp only [o, tailPolicy, A, if_pos (lt.trans_eq hfinal), if_pos early]
    have ey : run y E <+: h :=
      List.prefix_of_prefix_length_le (ext y) ph (hstart.le.trans (Nat.le_of_not_gt early))
    have p : onPath h := ⟨y, hy, ey⟩
    have hz : Classical.choose p ∈ s ∧ run (Classical.choose p) E <+: h :=
      Classical.choose_spec p
    have eq : (run (Classical.choose p) E).length = (run y E).length :=
      (hj _ (hs hz.1)).trans hstart.symm
    have unique : Classical.choose p = y :=
      inj ((List.prefix_of_prefix_length_le hz.2 ey eq.le).eq_of_length eq)
    simp only [o, tailPolicy, A, if_neg early, if_pos (lt.trans_eq hfinal), dif_pos p, unique]
  exact (replay.eq_of_length_le ((Classical.choose_spec (hm y)).2 o hv)).symm

omit [DecidableEq Y] in
/-- The same selection when only the final common table is required. -/
theorem select_paths {T : ℕ} (run : Y → Policy H X → List H)
    (len : ∀ y o, 0 < (run y o).length ∧ (run y o).length ≤ T)
    (causal : ∀ y o o', (∀ h : List H, h <+: run y o →
      h.length < (run y o).length → o' h = o h) → run y o <+: run y o')
    (E : Policy H X) (inj : Function.Injective (fun y => run y E)) :
    ∃ (s : Finset Y) (g : Y → List H) (l : ℕ),
      Fintype.card Y ≤ T^2 * s.card ∧ (∀ y ∈ s, (g y).length = l) ∧
      (∀ b : Table X, ∃ o : Policy H X, ∀ y ∈ s, run y o = g y ∧ o (g y) = b) := by
  obtain ⟨s, g, l, A, size, hl, realize⟩ := select_paths_switch run len causal E inj
  refine ⟨s, g, l, size, hl, ?_⟩
  intro b
  exact ⟨tailPolicy A l b, fun y hy => ⟨realize b y hy, tailPolicy_at A l b (hl y hy)⟩⟩

end Langford
end

/- Part 4: Records -/

/-!
From actual training histories to a finite stochastic channel. The guarantee
below tests only experiments with a common final read table and positive
common length on the labels of positive probability. No other labels are
constrained. Binary regret uses the feature-conditional target mean.
-/
noncomputable section
open Finset
namespace Langford

abbrev Training (X : Type) := Train (X × UnitVal) X
abbrev Record (X : Type) := List (X × UnitVal)

variable {X Y I : Type} [DecidableEq X]

namespace Record

/-- Each occurrence contributes one, including repeated features. -/
noncomputable def count (x : X) : Record X → ℝ
  | [] => 0
  | (z, _) :: h => (if x = z then 1 else 0) + count x h

/-- Sum of the real targets emitted at one feature. -/
noncomputable def total (x : X) : Record X → ℝ
  | [] => 0
  | (z, a) :: h => (if x = z then (a : ℝ) else 0) + total x h

noncomputable def rows (h : Record X) : Finset X := (h.map Prod.fst).toFinset

theorem rows_card_le (h : Record X) : (rows h).card ≤ h.length := by
  simpa only [List.length_map] using List.toFinset_card_le (h.map Prod.fst)

theorem total_bounds (x : X) (h : Record X) :
    0 ≤ total x h ∧ total x h ≤ count x h := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons r h ih =>
    obtain ⟨z, a⟩ := r
    by_cases eq : x = z
    · simp only [total, count, if_pos eq]
      exact ⟨add_nonneg a.property.1 ih.1, add_le_add a.property.2 ih.2⟩
    · simpa only [total, count, if_neg eq, zero_add] using ih

theorem count_pos (x : X) (h : Record X) : 0 < count x h ↔ x ∈ rows h := by
  induction h with
  | nil => simp [count, rows]
  | cons r h ih =>
    obtain ⟨z, a⟩ := r
    by_cases eq : x = z
    · have hn := (total_bounds x h).1.trans (total_bounds x h).2
      have hp : 0 < 1 + count x h := add_pos_of_pos_of_nonneg zero_lt_one hn
      exact ⟨fun _ => by simp [rows, eq], fun _ => by simpa only [count, if_pos eq] using hp⟩
    · simpa [count, rows, eq] using ih

theorem count_sum (h : Record X) (t : Finset X) (ht : rows h ⊆ t) :
    ∑ x ∈ t, count x h = (h.length : ℝ) := by
  induction h with
  | nil => simp [count]
  | cons r h ih =>
    obtain ⟨z, a⟩ := r
    have hz : z ∈ t := ht (by simp [rows])
    have hs : rows h ⊆ t := by
      intro x hx
      apply ht
      simp [rows] at hx ⊢
      exact Or.inr hx
    simp only [count, sum_add_distrib, sum_ite_eq', if_pos hz, ih hs, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    exact add_comm _ _

/-- The conditional probability and first moment for one uniformly chosen
position in the list, given the original label. -/
noncomputable def freq (h : Record X) (x : X) : ℝ := count x h / h.length
noncomputable def moment (h : Record X) (x : X) : ℝ := total x h / h.length

theorem bounds (h : Record X) (x : X) :
    0 ≤ moment h x ∧ moment h x ≤ freq h x :=
  ⟨div_nonneg (total_bounds x h).1 (Nat.cast_nonneg _),
   div_le_div_of_nonneg_right (total_bounds x h).2 (Nat.cast_nonneg _)⟩

theorem freq_pos (h : Record X) (hp : 0 < h.length) (x : X) :
    0 < freq h x ↔ x ∈ rows h := by
  have hl : (0 : ℝ) < h.length := Nat.cast_pos.mpr hp
  rw [freq, div_pos_iff_of_pos_right hl, count_pos]

theorem mean_bounds (h : Record X) (x : X) :
    0 ≤ moment h x / freq h x ∧ moment h x / freq h x ≤ 1 := by
  obtain ⟨hn, hle⟩ := bounds h x
  have hf := hn.trans hle
  refine ⟨div_nonneg hn hf, ?_⟩
  rcases hf.eq_or_lt with eq | lt
  · simp [← eq]
  · exact (div_le_iff₀ lt).mpr (by simpa using hle)

/-- The empty history and unoccupied features receive zero by division by zero. -/
noncomputable def empirical : Policy (X × UnitVal) X := fun h x =>
  ⟨moment h x / freq h x, mean_bounds h x⟩

variable [Fintype I]

noncomputable def unionRows (a : I → Record X) : Finset X := univ.biUnion (fun i => rows (a i))

noncomputable def mass (a : I → Record X) (p : I → ℝ) (x : X) : ℝ :=
  ∑ i, freq (a i) x * p i

noncomputable def firstMoment (a : I → Record X) (p : I → ℝ) (x : X) : ℝ :=
  ∑ i, moment (a i) x * p i

noncomputable def binaryRisk (a : I → Record X) (p : I → ℝ) (b : Table X) : ℝ :=
  ∑ x ∈ unionRows a, mass a p x * ((b x : ℝ) - firstMoment a p x / mass a p x)^2

theorem empirical_zero (h : Record X) {p : I → ℝ} (hp : Interior p) :
    binaryRisk (fun _ : I => h) p (empirical h) = 0 := by
  apply sum_eq_zero
  intro x _
  simp only [mass, firstMoment, ← Finset.mul_sum, hp.2, mul_one, empirical,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

end Record

/-- Direct loss comparison on common endpoints. Each member of the finite
support I is identified with a distinct original label via e. -/
noncomputable def Guarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.binaryRisk a p b

variable {P : Y → Training X} {d : Y → Decoder X} {C : ℝ} {T : ℕ}

namespace Guarantee

theorem exact_at_common_history (risk : Guarantee P d C) [Fintype I]
    (e : I → Y) (he : Function.Injective e) (h : Record X) (hl : 0 < h.length)
    (same : ∀ i, (P (e i)).run Record.empirical [] = h)
    (p : I → ℝ) (hp : Interior p) (j : I) :
    ((d (e j)).eval (Record.empirical h) : ℝ) = p j := by
  have bound := risk I e he Record.empirical (fun _ => h) h.length (Record.empirical h)
    hl (fun i => ⟨same i, rfl, rfl⟩) p hp
  rw [Record.empirical_zero h hp, mul_zero] at bound
  have small : p j * (((d (e j)).eval (Record.empirical h) : ℝ) - p j)^2 ≤ 0 :=
    (single_le_sum (f := fun i => p i * (((d (e i)).eval (Record.empirical h) : ℝ) - p i)^2)
      (fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)) (mem_univ j)).trans bound
  by_contra ne
  exact (not_lt_of_ge small) (mul_pos (hp.1 j) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))

/-- A collision would require the same decoder output to be 1 and 1/2. -/
theorem empirical_injective (risk : Guarantee P d C)
    (pos : ∀ y, 0 < ((P y).run Record.empirical []).length) :
    Function.Injective (fun y => (P y).run Record.empirical []) := by
  intro y z eq
  by_contra ne
  let h := (P y).run Record.empirical []
  have point : ((d y).eval (Record.empirical h) : ℝ) = 1 :=
    risk.exact_at_common_history (fun _ : Unit => y) (fun _ _ _ => Subsingleton.elim _ _)
      h (pos y) (fun _ => rfl) (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩ ()
  let e : Bool → Y := fun i => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, (P (e i)).run Record.empirical [] = h := by
    intro i
    cases i
    · exact eq.symm
    · rfl
  have fair : ((d y).eval (Record.empirical h) : ℝ) = 1 / 2 :=
    risk.exact_at_common_history e inj h (pos y) same (fun _ => 1 / 2)
      ⟨fun _ => by norm_num, by norm_num⟩ true
  rw [point] at fair
  norm_num at fair

end Guarantee

namespace Record

variable [Fintype I]

noncomputable def channel (a : I → Record X) (hp : ∀ i, 0 < (a i).length) :
    Channel I (unionRows a) where
  A x i := freq (a i) x.val
  B x i := moment (a i) x.val
  nonneg x i := (bounds (a i) x.val).1
  le x i := (bounds (a i) x.val).2
  col i := by
    have hs : rows (a i) ⊆ unionRows a :=
      fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
    have hl : (0 : ℝ) < (a i).length := Nat.cast_pos.mpr (hp i)
    rw [sum_coe_sort (unionRows a) (freq (a i))]
    simp only [freq, div_eq_mul_inv, ← sum_mul, count_sum _ _ hs,
      mul_inv_cancel₀ hl.ne']
  occupied x := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp x.property
    exact ⟨i, (freq_pos (a i) (hp i) x.val).mpr hi⟩

theorem channel_degree (a : I → Record X) (hp : ∀ i, 0 < (a i).length)
    (bound : ∀ i, (a i).length ≤ T) : Degree (channel a hp) T := by
  intro i
  apply le_trans _ ((rows_card_le (a i)).trans (bound i))
  apply card_le_card_of_injOn (fun x : unionRows a => x.val)
  · intro x hx
    exact (freq_pos (a i) (hp i) x.val).mp (mem_filter.mp hx).2
  · exact fun _ _ _ _ eq => Subtype.ext eq

/-- Extend to all features by a fixed zero away from the occupied rows. -/
noncomputable def extend (t : Finset X) (b : Table t) : Table X := fun x =>
  if hx : x ∈ t then b ⟨x, hx⟩ else ⟨0, le_rfl, zero_le_one⟩

theorem extend_val (t : Finset X) (b : Table t) (x : t) :
    extend t b x.val = b x := by
  simp only [extend, dif_pos x.property]

theorem channel_risk (a : I → Record X) (hp : ∀ i, 0 < (a i).length)
    (p : I → ℝ) (b : Table (unionRows a)) :
    binaryRisk a p (extend (unionRows a) b) =
      ∑ x, (channel a hp).mass p x * ((b x : ℝ) - (channel a hp).mean p x)^2 := by
  unfold binaryRisk
  rw [← sum_coe_sort]
  apply sum_congr rfl
  intro x _
  rw [extend_val]
  rfl

omit [Fintype I] in
theorem extend_reads (f : I → Table X → ℝ) (hf : LocalReads f T) (t : Finset X) :
    LocalReads (fun i b => f i (extend t b)) T := by
  intro i b
  obtain ⟨Q, hQ, replay⟩ := hf i (extend t b)
  refine ⟨univ.filter (fun x : t => x.val ∈ Q), ?_, ?_⟩
  · apply le_trans _ hQ
    apply card_le_card_of_injOn (fun x : t => x.val)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro b' agree
    apply replay
    intro x hx
    by_cases ht : x ∈ t
    · simp only [extend, dif_pos ht]
      exact agree ⟨x, ht⟩ (mem_filter.mpr ⟨mem_univ _, hx⟩)
    · simp only [extend, dif_neg ht]

end Record

/-- Extract a finite channel and decoder, with both budgets preserved. -/
theorem extract_channel [Fintype Y] (risk : Guarantee P d C)
    (len : ∀ y o, 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T)
    (reads : ∀ y b, ((d y).reads b).length ≤ T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ LocalReads f T ∧ Global M f C := by
  obtain ⟨s, g, l, size, hl, realize⟩ :=
    select_paths (fun y o => (P y).run o []) len (Train.causal P) Record.empirical
      (risk.empirical_injective (fun y => (len y _).1))
  let a : s → Record X := fun i => g i.val
  have limits (i : s) : 0 < (a i).length ∧ (a i).length ≤ T := by
    obtain ⟨o, ho⟩ := realize (fun _ => ⟨0, le_rfl, zero_le_one⟩)
    change 0 < (g i.val).length ∧ (g i.val).length ≤ T
    rw [← (ho i.val i.property).1]
    exact len i.val o
  let t := Record.unionRows a
  let hp := fun i => (limits i).1
  let f := fun (i : s) (b : Table X) => ((d i.val).eval b : ℝ)
  refine ⟨s, t, Record.channel a hp, (fun i b => f i (Record.extend t b)), size,
    Record.channel_degree a hp (fun i => (limits i).2), ?_, ?_⟩
  · apply Record.extend_reads
    exact Decoder.localReads (fun i : s => d i.val) (fun i b => reads i.val b)
  · intro p hpos b
    obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, p j ≠ 0 by rw [hpos.2]; exact one_ne_zero)
    have pos : 0 < l := (hp i).trans_eq (hl i.val i.property)
    obtain ⟨o, ho⟩ := realize (Record.extend t b)
    have hg := risk s Subtype.val Subtype.val_injective o a l (Record.extend t b) pos
      (fun j => ⟨(ho j.val j.property).1, hl j.val j.property, (ho j.val j.property).2⟩) p hpos
    rw [Record.channel_risk a hp p b] at hg
    exact hg

end Langford
end

/- Part 5: Finite -/

/-!
Finite lookup suffices. A single rectangle of histories and features is used
for all labels in each experiment, preserving equality of final tables even
at features that the decoder does not read. Values and history keys are exact.
-/
noncomputable section
open Finset
namespace Langford

variable {H X I Y : Type}

noncomputable def FiniteTable (b : Table X) : Prop :=
  ∃ V : Finset X, ∀ x, x ∉ V → (b x : ℝ) = 0

noncomputable def FinitePolicy (o : Policy H X) : Prop :=
  ∃ (U : Finset (List H)) (V : Finset X), ∀ h x, h ∉ U ∨ x ∉ V → (o h x : ℝ) = 0

noncomputable def clipTable (V : Finset X) (b : Table X) : Table X := by
  classical
  exact fun x => if x ∈ V then b x else ⟨0, le_rfl, zero_le_one⟩

theorem clipTable_eq (V : Finset X) (b : Table X) {x : X} (hx : x ∈ V) :
    clipTable V b x = b x := by
  classical
  simp only [clipTable, if_pos hx]

theorem clipTable_finite (V : Finset X) (b : Table X) : FiniteTable (clipTable V b) := by
  classical
  refine ⟨V, ?_⟩
  intro x hx
  simp only [clipTable, if_neg hx]

noncomputable def clipPolicy (U : Finset (List H)) (V : Finset X) (o : Policy H X) : Policy H X := by
  classical
  exact fun h => if h ∈ U then clipTable V (o h) else fun _ => ⟨0, le_rfl, zero_le_one⟩

theorem clipPolicy_eq (U : Finset (List H)) (V : Finset X) (o : Policy H X)
    {h : List H} (hh : h ∈ U) : clipPolicy U V o h = clipTable V (o h) := by
  classical
  simp only [clipPolicy, if_pos hh]

theorem clipPolicy_finite (U : Finset (List H)) (V : Finset X) (o : Policy H X) :
    FinitePolicy (clipPolicy U V o) := by
  classical
  refine ⟨U, V, ?_⟩
  intro h x outside
  by_cases hh : h ∈ U
  · have hx := outside.resolve_left (not_not.mpr hh)
    simp only [clipPolicy, if_pos hh, clipTable, if_neg hx]
  · simp only [clipPolicy, if_neg hh]

namespace Train

/-- All reads on this execution, including reads before the first emission
and after the last. Each entry records the history at the time of the read. -/
noncomputable def probes : Train H X → Policy H X → List H → List (List H × X)
  | .stop, _, _ => []
  | .emit a next, o, h => next.probes o (h ++ [a])
  | .read x next, o, h => (h, x) :: (next (o h x)).probes o h

theorem replay (P : Train H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ p ∈ P.probes o h, o' p.1 p.2 = o p.1 p.2) :
    P.run o' h = P.run o h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih _ agree
  | read x next ih =>
    simp only [probes, List.mem_cons] at agree
    have eq : o' h x = o h x := agree (h, x) (Or.inl rfl)
    simp only [run, eq]
    exact ih (o h x) h (fun p hp => agree p (Or.inr hp))

/-- Simultaneous exact replay. Besides all visited keys, keep the terminal
histories and any requested extra features in the rectangle. -/
theorem finite_replay [Fintype I] (P : I → Train H X) (o : Policy H X) (S : Finset X) :
    ∃ (o' : Policy H X) (V : Finset X), FinitePolicy o' ∧ S ⊆ V ∧
      ∀ i, (P i).run o' [] = (P i).run o [] ∧
        o' ((P i).run o []) = clipTable V (o ((P i).run o [])) := by
  classical
  let keys := univ.biUnion (fun i => ((P i).probes o []).toFinset)
  let U := (univ.image (fun i => (P i).run o [])) ∪ keys.image Prod.fst
  let V := S ∪ keys.image Prod.snd
  refine ⟨clipPolicy U V o, V, clipPolicy_finite U V o, fun _ hx => mem_union.mpr (Or.inl hx), ?_⟩
  intro i
  constructor
  · apply replay
    intro p hp
    have hk : p ∈ keys := mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hp⟩
    have hh : p.1 ∈ U := mem_union.mpr (Or.inr (mem_image_of_mem _ hk))
    have hx : p.2 ∈ V := mem_union.mpr (Or.inr (mem_image_of_mem _ hk))
    rw [clipPolicy_eq U V o hh, clipTable_eq V _ hx]
  · exact clipPolicy_eq U V o (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i))))

end Train

theorem Decoder.reads_replay (d : Decoder X) (b b' : Table X)
    (agree : ∀ x ∈ d.menu b, b' x = b x) : d.reads b' = d.reads b := by
  induction d with
  | stop => rfl
  | read x next ih =>
    simp only [mem_menu, reads, List.mem_cons] at agree
    simp only [reads, agree x (Or.inl rfl)]
    exact congrArg (List.cons x)
      (ih (b x) (fun z hz => agree z (Or.inr ((mem_menu _ _ _).mp hz))))

noncomputable def FiniteTrainBudget (P : Y → Training X) (T : ℕ) : Prop :=
  ∀ y o, FinitePolicy o → 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T

noncomputable def FiniteReadBudget (d : Y → Decoder X) (T : ℕ) : Prop :=
  ∀ y b, FiniteTable b → ((d y).reads b).length ≤ T

variable {P : Y → Training X} {d : Y → Decoder X} {T : ℕ} {C : ℝ}

theorem FiniteTrainBudget.all (bound : FiniteTrainBudget P T) :
    ∀ y o, 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T := by
  intro y o
  obtain ⟨o', _, fin, _, same⟩ := Train.finite_replay (fun _ : Unit => P y) o ∅
  rw [← (same ()).1]
  exact bound y o' fin

theorem FiniteReadBudget.all (bound : FiniteReadBudget d T) :
    ∀ y b, ((d y).reads b).length ≤ T := by
  intro y b
  let V := (d y).menu b
  have eq := (d y).reads_replay b (clipTable V b) (fun _ hx => clipTable_eq V b hx)
  rw [← eq]
  exact bound y _ (clipTable_finite V b)

theorem finiteTrainBudget_iff : FiniteTrainBudget P T ↔
    ∀ y o, 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T :=
  ⟨FiniteTrainBudget.all, fun bound y o _ => bound y o⟩

theorem finiteReadBudget_iff : FiniteReadBudget d T ↔
    ∀ y b, ((d y).reads b).length ≤ T :=
  ⟨FiniteReadBudget.all, fun bound y b _ => bound y b⟩

variable [DecidableEq X]

/-- Only finite lookup policies with finite terminal tables are tested. -/
noncomputable def FiniteGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      FinitePolicy o → FiniteTable b →
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.binaryRisk a p b

/-- Preserve the entire experiment at a common endpoint, for any loss using
only the decoder answers and the table on occupied features. -/
theorem replay_finite_experiment (d : Y → Decoder X) [Fintype I] (e : I → Y)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X)
    (endpoints : ∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) :
    ∃ (o' : Policy (X × UnitVal) X) (b' : Table X), FinitePolicy o' ∧ FiniteTable b' ∧
      (∀ i, (P (e i)).run o' [] = a i ∧ (a i).length = l ∧ o' (a i) = b') ∧
      (∀ i, (d (e i)).eval b' = (d (e i)).eval b) ∧
      (∀ x ∈ Record.unionRows a, b' x = b x) := by
  let Q := univ.biUnion (fun i => (d (e i)).menu b)
  obtain ⟨o', V, ho', hV, rep⟩ :=
    Train.finite_replay (fun i => P (e i)) o (Record.unionRows a ∪ Q)
  have ends (i : I) : (P (e i)).run o' [] = a i ∧ (a i).length = l ∧
      o' (a i) = clipTable V b := by
    obtain ⟨ha, len, hb⟩ := endpoints i
    refine ⟨(rep i).1.trans ha, len, ?_⟩
    have h := (rep i).2
    rw [ha, hb] at h
    exact h
  have eval_eq (i : I) : (d (e i)).eval (clipTable V b) = (d (e i)).eval b := by
    apply Decoder.replay
    intro x hx
    exact clipTable_eq V b (hV (mem_union.mpr (Or.inr
      (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩))))
  exact ⟨o', clipTable V b, ho', clipTable_finite V b, ends, eval_eq,
    fun _ hx => clipTable_eq V b (hV (mem_union.mpr (Or.inl hx)))⟩

theorem FiniteGuarantee.guarantee (risk : FiniteGuarantee P d C) : Guarantee P d C := by
  intro I _ e he o a l b hl endpoints p hp
  obtain ⟨o', b', ho', hb', ends, eval_eq, rows_eq⟩ :=
    replay_finite_experiment d e o a l b endpoints
  have loss_eq : Record.binaryRisk a p b' = Record.binaryRisk a p b := by
    apply sum_congr rfl
    intro x hx
    rw [rows_eq x hx]
  have h := risk I e he o' a l b' ho' hb' hl ends p hp
  simpa only [eval_eq, loss_eq] using h

theorem finiteGuarantee_iff : FiniteGuarantee P d C ↔ Guarantee P d C :=
  ⟨FiniteGuarantee.guarantee, fun risk I _ e he o a l b _ _ => risk I e he o a l b⟩

theorem extract_finite_channel [Fintype Y] (risk : FiniteGuarantee P d C)
    (len : FiniteTrainBudget P T) (reads : FiniteReadBudget d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ LocalReads f T ∧ Global M f C :=
  extract_channel risk.guarantee len.all reads.all

end Langford
end

/- Part 6: Unroll -/

/-!
Bounded operational executions and their decision trees.

The state type can store the entire computation. Each next step summarizes
all internal work until the next oracle action or return. A stuck step
models internal divergence and has no terminating run. Initial states
depend only on the label supplied to a fresh invocation.

Unrolling is total at every reply sequence. Its correctness hypotheses
concern just one actual run at a time, so no action bound is needed on
inconsistent answers, unreachable states or excluded policies.
-/
noncomputable section
namespace Langford

variable {Y H X S : Type}

inductive TrainAction (H X S : Type) where
  | stop
  | emit (a : H) (state : S)
  | read (x : X) (resume : UnitVal → S)
  | stuck

structure Trainer (Y H X S : Type) where
  start : Y → S
  step : S → TrainAction H X S

namespace Trainer

/-- A run from a configuration and history records the total number of
oracle actions, the final history, and all reads with their histories. -/
inductive Run (A : Trainer Y H X S) (o : Policy H X) :
    S → List H → ℕ → List H → List (List H × X) → Prop where
  | stop {s h} : A.step s = .stop → Run A o s h 0 h []
  | emit {s h a s' n out reads} : A.step s = .emit a s' →
      Run A o s' (h ++ [a]) n out reads → Run A o s h (n+1) out reads
  | read {s h x k n out reads} : A.step s = .read x k →
      Run A o (k (o h x)) h n out reads → Run A o s h (n+1) out ((h,x) :: reads)

variable (A : Trainer Y H X S)

noncomputable def unroll : ℕ → S → Train H X
  | 0, _ => .stop
  | n+1, s => match A.step s with
    | .stop | .stuck => .stop
    | .emit a s' => .emit a (unroll n s')
    | .read x k => .read x (fun v => unroll n (k v))

noncomputable def tree (T : ℕ) (y : Y) : Train H X := A.unroll T (A.start y)

variable {A} {o : Policy H X} {s : S} {h out : List H} {n T : ℕ} {reads : List (List H × X)}

theorem Run.account (run : A.Run o s h n out reads) :
    out.length + reads.length = h.length + n := by
  induction run with
  | stop => simp
  | emit _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil] at ih; omega
  | read _ _ ih => rw [List.length_cons]; omega

theorem Run.unroll_correct (run : A.Run o s h n out reads) (bound : n ≤ T) :
    (A.unroll T s).run o h = out ∧ (A.unroll T s).probes o h = reads := by
  induction run generalizing T with
  | stop eq => cases T <;> simp [unroll, eq, Train.run, Train.probes]
  | emit eq _ ih =>
    cases T with
    | zero => omega
    | succ T =>
      rw [unroll, eq]
      exact ih (Nat.le_of_succ_le_succ bound)
  | read eq _ ih =>
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨hout, hr⟩ := ih (Nat.le_of_succ_le_succ bound)
      simp only [unroll, eq, Train.run, Train.probes, hout, hr, and_self]

theorem tree_correct {y : Y} (run : A.Run o (A.start y) [] n out reads) (bound : n ≤ T) :
    (A.tree T y).run o [] = out ∧ (A.tree T y).probes o [] = reads :=
  run.unroll_correct bound

theorem first_emit (ht : 0 < T) (first : ∀ y, ∃ a s, A.step (A.start y) = .emit a s) :
    ∀ y, ∃ a next, A.tree T y = Train.emit a next := by
  intro y
  obtain ⟨a, s, eq⟩ := first y
  cases T with
  | zero => omega
  | succ n => exact ⟨a, A.unroll n s, by rw [tree, unroll, eq]⟩

end Trainer

inductive PredictAction (X S : Type) where
  | stop (answer : UnitVal)
  | read (x : X) (resume : UnitVal → S)
  | stuck

structure Predictor (Y X S : Type) where
  start : Y → S
  step : S → PredictAction X S

namespace Predictor

/-- The list records the order of queries, including repetitions. -/
inductive Run (A : Predictor Y X S) (b : Table X) : S → UnitVal → List X → Prop where
  | stop {s a} : A.step s = .stop a → Run A b s a []
  | read {s x k a reads} : A.step s = .read x k →
      Run A b (k (b x)) a reads → Run A b s a (x :: reads)

variable (A : Predictor Y X S)

/-- Returning an answer costs no oracle action, even after the last read. -/
noncomputable def unroll : ℕ → S → Decoder X
  | 0, s => match A.step s with
    | .stop a => .stop a
    | _ => .stop ⟨0, le_rfl, zero_le_one⟩
  | n+1, s => match A.step s with
    | .stop a => .stop a
    | .read x k => .read x (fun v => unroll n (k v))
    | .stuck => .stop ⟨0, le_rfl, zero_le_one⟩

noncomputable def tree (T : ℕ) (y : Y) : Decoder X := A.unroll T (A.start y)

variable {A} {b : Table X} {s : S} {a : UnitVal} {reads : List X} {T : ℕ}

theorem Run.unroll_correct (run : A.Run b s a reads) (bound : reads.length ≤ T) :
    (A.unroll T s).eval b = a ∧ (A.unroll T s).reads b = reads := by
  induction run generalizing T with
  | stop eq => cases T <;> simp [unroll, eq, Decoder.eval, Decoder.reads]
  | read eq _ ih =>
    rw [List.length_cons] at bound
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨ha, hr⟩ := ih (Nat.le_of_succ_le_succ bound)
      simp only [unroll, eq, Decoder.eval, Decoder.reads, ha, hr, and_self]

theorem tree_correct {y : Y} (run : A.Run b (A.start y) a reads) (bound : reads.length ≤ T) :
    (A.tree T y).eval b = a ∧ (A.tree T y).reads b = reads :=
  run.unroll_correct bound

end Predictor
end Langford
end

/- Part 7: Pooling -/

/-!
Pooling all occurrences and sampling within a uniformly sized record
give the same binary law. The equality covers every real-valued test
of an occurrence, including repeated features with different targets.
The feature-conditional comparator and its excess risk are also derived
directly from sums of squared losses over the records.
-/

noncomputable section
open Finset
namespace Langford

variable {X Y I : Type}

namespace Record
variable [Fintype I]

noncomputable def expectedLength (a : I → Record X) (p : I → ℝ) : ℝ :=
  ∑ i, (a i).length * p i

theorem expectedLength_eq (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hlen : ∀ i, (a i).length = l) :
    expectedLength a p = (l : ℝ) := by
  simp only [expectedLength, hlen, ← mul_sum, hp.2, mul_one]

private theorem pooled_sum (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hlen : ∀ i, (a i).length = l) (v : I → ℝ) :
    (∑ i, v i * p i) / expectedLength a p = ∑ i, v i / (a i).length * p i := by
  rw [expectedLength_eq a hp hlen, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [hlen i, div_eq_mul_inv]
  ring

/-- Both sampling rules have the same expectation for every test of
    the emitted pair. List.map retains repetitions and their multiplicity. -/
theorem pooled_occurrences (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hl : 0 < l) (hlen : ∀ i, (a i).length = l) (v : X × UnitVal → ℝ) :
    0 < expectedLength a p ∧
    (∑ i, ((a i).map v).sum * p i) / expectedLength a p =
      ∑ i, ((a i).map v).sum / (a i).length * p i := by
  exact ⟨by rw [expectedLength_eq a hp hlen]; exact Nat.cast_pos.mpr hl,
    pooled_sum a hp hlen (fun i => ((a i).map v).sum)⟩

variable [DecidableEq X]

noncomputable def pooledMass (a : I → Record X) (p : I → ℝ) (x : X) : ℝ :=
  (∑ i, count x (a i) * p i) / expectedLength a p

noncomputable def pooledFirstMoment (a : I → Record X) (p : I → ℝ) (x : X) : ℝ :=
  (∑ i, total x (a i) * p i) / expectedLength a p

noncomputable def pooledBinaryRisk (a : I → Record X) (p : I → ℝ) (b : Table X) : ℝ :=
  ∑ x ∈ unionRows a,
    pooledMass a p x * ((b x : ℝ) - pooledFirstMoment a p x / pooledMass a p x)^2

theorem pooledMass_eq (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hlen : ∀ i, (a i).length = l) (x : X) :
    pooledMass a p x = mass a p x :=
  pooled_sum a hp hlen (fun i => count x (a i))

theorem pooledFirstMoment_eq (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hlen : ∀ i, (a i).length = l) (x : X) :
    pooledFirstMoment a p x = firstMoment a p x :=
  pooled_sum a hp hlen (fun i => total x (a i))

theorem pooledBinaryRisk_eq (a : I → Record X) {p : I → ℝ} (hp : Interior p)
    {l : ℕ} (hlen : ∀ i, (a i).length = l) (b : Table X) :
    pooledBinaryRisk a p b = binaryRisk a p b := by
  simp only [pooledBinaryRisk, pooledMass_eq a hp hlen, pooledFirstMoment_eq a hp hlen, binaryRisk]

/-- Sum of squared losses incurred at occurrences of one feature in a record. -/
noncomputable def rowSum (x : X) (r : ℝ) : Record X → ℝ
  | [] => 0
  | (z, t) :: h => (if x = z then (r - (t : ℝ))^2 else 0) + rowSum x r h

omit [Fintype I] in
private theorem rowSum_diff (h : Record X) (x : X) (r s : ℝ) :
    rowSum x r h - rowSum x s h =
      count x h * (r^2 - s^2) - 2 * total x h * (r - s) := by
  induction h with
  | nil => simp [rowSum, count, total]
  | cons z h ih =>
    obtain ⟨y, t⟩ := z
    by_cases he : x = y
    · simp only [rowSum, count, total, if_pos he]
      linarith only [ih]
    · simpa only [rowSum, count, total, if_neg he, zero_add] using ih

/-- The contribution at one feature to the expected squared loss. -/
noncomputable def rowLoss (a : I → Record X) (p : I → ℝ) (x : X) (r : ℝ) : ℝ :=
  ∑ i, rowSum x r (a i) / (a i).length * p i

private theorem rowLoss_diff (a : I → Record X) (p : I → ℝ) (x : X) (r s : ℝ) :
    rowLoss a p x r - rowLoss a p x s =
      mass a p x * (r^2 - s^2) - 2 * firstMoment a p x * (r - s) := by
  simp only [rowLoss, mass, firstMoment, freq, moment, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul, ← sub_div, rowSum_diff]
  ring

/-- Exact excess risk for any real reply at an occupied row. The identity
    holds even if the records have unequal positive lengths. -/
theorem rowLoss_excess (a : I → Record X) (hl : ∀ i, 0 < (a i).length)
    {p : I → ℝ} (hp : Interior p) {x : X} (hx : x ∈ unionRows a) (r : ℝ) :
    rowLoss a p x r - rowLoss a p x (firstMoment a p x / mass a p x) =
      mass a p x * (r - firstMoment a p x / mass a p x)^2 := by
  have hm : 0 < mass a p x := (channel a hl).mass_pos hp ⟨x, hx⟩
  rw [rowLoss_diff]
  field_simp
  ring

theorem mean_optimal (a : I → Record X) (hl : ∀ i, 0 < (a i).length)
    {p : I → ℝ} (hp : Interior p) {x : X} (hx : x ∈ unionRows a) :
    let m := firstMoment a p x / mass a p x
    (0 ≤ m ∧ m ≤ 1) ∧ ∀ r : ℝ, r ≠ m → rowLoss a p x m < rowLoss a p x r := by
  refine ⟨(channel a hl).mean_bounds hp ⟨x, hx⟩, ?_⟩
  intro r hr
  apply sub_pos.mp
  rw [rowLoss_excess a hl hp hx]
  exact mul_pos ((channel a hl).mass_pos hp ⟨x, hx⟩) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))

theorem binaryRisk_excess (a : I → Record X) (hl : ∀ i, 0 < (a i).length)
    {p : I → ℝ} (hp : Interior p) (b : Table X) :
    binaryRisk a p b =
      (∑ x ∈ unionRows a, rowLoss a p x (b x : ℝ)) -
      ∑ x ∈ unionRows a, rowLoss a p x (firstMoment a p x / mass a p x) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  exact (rowLoss_excess a hl hp hx (b x : ℝ)).symm

omit [Fintype I] [DecidableEq X] in
noncomputable def squaredLoss (b : Table X) (z : X × UnitVal) : ℝ :=
  ((b z.1 : ℝ) - (z.2 : ℝ))^2

omit [DecidableEq X] in
noncomputable def expectedLoss (a : I → Record X) (p : I → ℝ) (b : Table X) : ℝ :=
  ∑ i, ((a i).map (squaredLoss b)).sum / (a i).length * p i

omit [Fintype I] in
private theorem sum_rowSum (h : Record X) (t : Finset X) (ht : rows h ⊆ t) (b : Table X) :
    ∑ x ∈ t, rowSum x (b x : ℝ) h = (h.map (squaredLoss b)).sum := by
  induction h with
  | nil => simp [rowSum]
  | cons z h ih =>
    obtain ⟨y, r⟩ := z
    have hy : y ∈ t := ht (by simp [rows])
    have hs : rows h ⊆ t := by
      intro x hx
      apply ht
      simp [rows] at hx ⊢
      exact Or.inr hx
    simp only [rowSum, sum_add_distrib, sum_ite_eq', if_pos hy, ih hs,
      List.map_cons, List.sum_cons, squaredLoss]

theorem expectedLoss_by_feature (a : I → Record X) (p : I → ℝ) (b : Table X) :
    expectedLoss a p b = ∑ x ∈ unionRows a, rowLoss a p x (b x : ℝ) := by
  unfold expectedLoss rowLoss
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hs : rows (a i) ⊆ unionRows a :=
    fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  simp only [div_eq_mul_inv, ← sum_mul, sum_rowSum (a i) (unionRows a) hs b]

/-- The risk equals the difference of expected squared losses computed
    over actual list positions. The comparator is a legal reply table. -/
theorem binaryRisk_expectedLoss (a : I → Record X) (hl : ∀ i, 0 < (a i).length)
    {p : I → ℝ} (hp : Interior p) (b : Table X) :
    binaryRisk a p b = expectedLoss a p b -
      expectedLoss a p (extend (unionRows a) ((channel a hl).bayes p hp)) := by
  rw [binaryRisk_excess a hl hp, expectedLoss_by_feature, expectedLoss_by_feature]
  congr 1
  apply sum_congr rfl
  intro x hx
  have he := extend_val (unionRows a) ((channel a hl).bayes p hp) ⟨x, hx⟩
  dsimp only at he
  rw [he]
  rfl

end Record

variable [DecidableEq X]

/-- The common-endpoint guarantee with normalization after pooling. -/
noncomputable def PooledGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.pooledBinaryRisk a p b

theorem pooledGuarantee_iff (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) :
    PooledGuarantee P d C ↔ Guarantee P d C := by
  constructor
  · intro h I _ e he o a l b hl same p hp
    have hr := h I e he o a l b hl same p hp
    rwa [Record.pooledBinaryRisk_eq a hp (fun i => (same i).2.1) b] at hr
  · intro h I _ e he o a l b hl same p hp
    rw [Record.pooledBinaryRisk_eq a hp (fun i => (same i).2.1) b]
    exact h I e he o a l b hl same p hp

end Langford
end

/- Part 8: Growth -/

/-!
Concrete witnesses on the subsequence k = 4^(2L). The natural number
selection works for every real constant and arbitrary starting scale.
-/

noncomputable section
namespace Langford

-- A bounded rational sequence has an integer upper bound, and so does
-- its represented real. This keeps the imports at Data.Real.Basic.
theorem nat_above (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  induction x using Real.ind_mk with
  | h f =>
    obtain ⟨q, _, hb⟩ := f.bounded' 0
    have hf : Real.mk f ≤ (q : ℝ) := by
      apply Real.mk_le_of_forall_le
      exact ⟨0, fun i _ => Rat.cast_le.mpr (abs_lt.mp (hb i)).2.le⟩
    have hq : (q : ℝ) ≤ (q.num.toNat : ℝ) := by
      have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
      rw [Rat.cast_def]
      apply (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
      calc
        _ ≤ (q.num.toNat : ℝ) := by exact_mod_cast (show q.num ≤ (q.num.toNat : ℤ) by omega)
        _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hd
    refine ⟨q.num.toNat + 1, (hf.trans hq).trans_lt ?_⟩
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

private theorem quartic_growth (L : ℕ) (hL : 4 ≤ L) : L^4 ≤ 4^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : (n + 1)^4 ≤ 4 * n^4 := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (4 : ℕ)^4 by norm_num)
      calc
        _ = (4 * (n + 1))^4 := (mul_pow _ _ _).symm
        _ ≤ (5 * n)^4 := Nat.pow_le_pow_left (by omega) _
        _ = 5^4 * n^4 := mul_pow _ _ _
        _ ≤ (4^4 * 4) * n^4 := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ 4 * n^4 := hstep
      _ ≤ 4 * 4^n := Nat.mul_le_mul_left _ ih
      _ = 4^(n+1) := by rw [pow_succ, mul_comm]

/-- Given a constant and a linear query budget, choose an explicit
    large enough scale to violate the matrix bound. -/
theorem large_instance (C : ℝ) (a L₀ : ℕ) (ha : 1 ≤ a) :
    ∃ L : ℕ, L₀ ≤ L ∧ 1 ≤ L ∧ 16 * (a*L)^3 * 4^L ≤ 4^(2*L) ∧
      299008 * (1+C)^2 * ((a*L : ℕ) : ℝ)^2 < (L : ℝ)^3 := by
  obtain ⟨b, hb⟩ := nat_above (299008 * (1+C)^2 * (a : ℝ)^2)
  let L := L₀ + 16 * a^3 + b
  have ha3 : 1 ≤ a^3 := by simpa using Nat.pow_le_pow_left ha 3
  have hbig : 16 * a^3 ≤ L := by dsimp [L]; omega
  have hL : 4 ≤ L := by omega
  refine ⟨L, by dsimp [L]; omega, by omega, ?_, ?_⟩
  · calc
      _ = (16 * a^3 * L^3) * 4^L := by ring
      _ ≤ (L * L^3) * 4^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbig)
      _ = L^4 * 4^L := by ring
      _ ≤ 4^L * 4^L := Nat.mul_le_mul_right _ (quartic_growth L hL)
      _ = 4^(2*L) := by rw [two_mul, pow_add 4 L L]
  · have hbL : (b : ℝ) ≤ L := Nat.cast_le.mpr (by dsimp [L]; omega)
    have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      _ = (299008 * (1+C)^2 * (a : ℝ)^2) * (L : ℝ)^2 := by rw [Nat.cast_mul]; ring
      _ < (L : ℝ) * (L : ℝ)^2 := mul_lt_mul_of_pos_right (hb.trans_le hbL) (pow_pos hpos 2)
      _ = _ := by ring

/-- Transfer the size threshold through the loss of at most a factor T²
    in the two selections of common transcript length. -/
theorem retained_size {k T n L : ℕ} (hk : k ≤ T^2 * n) (hT : 1 ≤ T)
    (hlarge : 16 * T^3 * 4^L ≤ k) : 16 * T * 4^L ≤ n := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < T^2 from pow_pos hT 2)
  calc
    T^2 * (16 * T * 4^L) = 16 * T^3 * 4^L := by ring
    _ ≤ k := hlarge
    _ ≤ T^2 * n := hk

end Langford
end

/- Part 9: Masking -/

/-!
The global table guarantee implies the exact local energy bound.
The menu depends on the base distribution and the requested label.
The direction is chosen afterwards. One finite step suffices.
-/

noncomputable section
open Finset
namespace Langford

variable {Y X : Type} [Fintype Y] [Fintype X]

private theorem one_target (M : Channel Y X) {C : ℝ} {f : Y → Table X → ℝ}
    (hg : Global M f C) (p : Y → ℝ) (hp : Interior p) (u : Y) (b : Table X) :
    p u * (f u b - p u)^2 ≤ C * ∑ x, M.mass p x * ((b x : ℝ) - M.mean p x)^2 := by
  refine le_trans ?_ (hg p hp b)
  exact single_le_sum (f := fun y => p y * (f y b - p y)^2)
    (fun y _ => mul_nonneg (hp.1 y).le (sq_nonneg _)) (mem_univ u)

private theorem bayes_exact (M : Channel Y X) {C : ℝ} {f : Y → Table X → ℝ}
    (hg : Global M f C) (p : Y → ℝ) (hp : Interior p) (u : Y) :
    f u (M.bayes p hp) = p u := by
  have h : p u * (f u (M.bayes p hp) - p u)^2 ≤ 0 := by
    simpa [Channel.bayes] using one_target M hg p hp u (M.bayes p hp)
  have he := le_antisymm h (mul_nonneg (hp.1 u).le (sq_nonneg _))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hp.1 u).ne'))

private theorem masked_bound [DecidableEq X] (M : Channel Y X)
    {C : ℝ} {f : Y → Table X → ℝ} (hg : Global M f C)
    (p : Y → ℝ) (hp : Interior p) (u : Y) (Q : Finset X)
    (replay : ∀ b : Table X, (∀ x ∈ Q, b x = M.bayes p hp x) →
      f u b = f u (M.bayes p hp))
    (q : Y → ℝ) (hq : Interior q) :
    q u * (p u - q u)^2 ≤ C * ∑ x ∈ Q, M.mass q x * (M.mean p x - M.mean q x)^2 := by
  let b : Table X := fun x => if x ∈ Q then M.bayes p hp x else M.bayes q hq x
  have he : f u b = p u :=
    (replay b (fun x hx => if_pos hx)).trans (bayes_exact M hg p hp u)
  have hb := one_target M hg q hq u b
  rw [he] at hb
  have hsum :
      ∑ x, M.mass q x * ((b x : ℝ) - M.mean q x)^2 =
        ∑ x ∈ Q, M.mass q x * (M.mean p x - M.mean q x)^2 := by
    calc
      _ = ∑ x ∈ Q, M.mass q x * ((b x : ℝ) - M.mean q x)^2 := by
        symm
        apply sum_subset (subset_univ Q)
        intro x _ hx
        simp [b, hx, Channel.bayes]
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        simp [b, hx, Channel.bayes]
  rwa [hsum] at hb

-- A putative strict gap survives a small multiplicative loss at both ends.
private theorem margin {v w : ℝ} (hw : 0 ≤ w) (hgap : w < v) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ w < (1 - h)^2 * v := by
  have hv := lt_of_le_of_lt hw hgap
  have hv4 : 0 < 4 * v := by positivity
  let h := (v - w) / (4 * v)
  have hd : h * (4 * v) = v - w := div_mul_cancel₀ _ hv4.ne'
  refine ⟨h, div_pos (sub_pos.mpr hgap) hv4, (div_lt_one hv4).mpr ?_, ?_⟩
  · linarith only [hw, hv]
  · calc
      w < (v + w) / 2 := by linarith only [hgap]
      _ = (1 - 2 * h) * v := by linarith only [hd]
      _ ≤ (1 - h)^2 * v :=
        mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg h]) hv.le

-- A step that works simultaneously at every coordinate.
theorem perturb (p z : Y → ℝ) (hp : Interior p) (hz : ∑ y, z y = 0)
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1) :
    ∃ (t : ℝ) (q : Y → ℝ), 0 < t ∧ Interior q ∧
      (∀ y, q y = p y + t * z y) ∧ (∀ y, (1 - h) * p y ≤ q y) := by
  let S := ∑ y, |z y| / p y
  have hnn : ∀ y, 0 ≤ |z y| / p y :=
    fun y => div_nonneg (abs_nonneg _) (hp.1 y).le
  have hS : 0 ≤ S := sum_nonneg (fun y _ => hnn y)
  have hS1 : 0 < 1 + S := by positivity
  let t := h / (1 + S)
  let q := fun y => p y + t * z y
  have ht : 0 < t := div_pos hh hS1
  have hmin : ∀ y, (1 - h) * p y ≤ q y := by
    intro y
    have hs : |z y| / p y ≤ S :=
      single_le_sum (f := fun i => |z i| / p i) (fun i _ => hnn i) (mem_univ y)
    have hab : |z y| ≤ (1 + S) * p y :=
      (div_le_iff₀ (hp.1 y)).mp (by linarith only [hs])
    have hn : t * (-z y) ≤ h * p y := calc
      _ ≤ t * ((1 + S) * p y) := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hab) ht.le
      _ = h * p y := by rw [← mul_assoc, show t * (1 + S) = h from div_mul_cancel₀ _ hS1.ne']
    dsimp [q]
    linarith only [hn]
  refine ⟨t, q, ht, ⟨fun y => lt_of_lt_of_le (mul_pos (sub_pos.mpr hh1) (hp.1 y))
    (hmin y), ?_⟩, fun _ => rfl, hmin⟩
  dsimp [q]
  rw [sum_add_distrib, ← mul_sum, hp.2, hz, mul_zero, add_zero]

private theorem center_row (M : Channel Y X) (p : Y → ℝ) (hp : Interior p) (x : X) :
    ∑ y, M.g p x y * p y = 0 := by
  simp only [Channel.g, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  change (∑ y, M.B x y * p y) - M.mean p x * M.mass p x = 0
  rw [Channel.mean, div_mul_cancel₀ _ (M.mass_pos hp x).ne', sub_self]

private theorem row_shift (M : Channel Y X) (p q z : Y → ℝ) (t : ℝ)
    (hp : Interior p) (hq : Interior q) (he : ∀ y, q y = p y + t * z y) (x : X) :
    M.mass q x * (M.mean q x - M.mean p x) = t * ∑ y, M.g p x y * z y := by
  calc
    _ = ∑ y, M.g p x y * q y := by
      rw [mul_sub, mul_comm (M.mass q x) (M.mean q x), Channel.mean,
        div_mul_cancel₀ _ (M.mass_pos hq x).ne']
      simp only [Channel.g, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      rw [mul_comm (M.mass q x)]
      rfl
    _ = (∑ y, M.g p x y * p y) + t * ∑ y, M.g p x y * z y := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [he y]
      ring
    _ = _ := by rw [center_row M p hp x, zero_add]

theorem row_bound (M : Channel Y X) (p q z : Y → ℝ) (t h : ℝ)
    (hp : Interior p) (hq : Interior q) (he : ∀ y, q y = p y + t * z y)
    (hmin : ∀ y, (1 - h) * p y ≤ q y) (x : X) :
    (1 - h) * (M.mass q x * (M.mean p x - M.mean q x)^2) ≤ M.score p z x * t^2 := by
  have hm : (1 - h) * M.mass p x ≤ M.mass q x := by
    rw [Channel.mass, Channel.mass, mul_sum]
    apply sum_le_sum
    intro y _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hmin y) (M.A_nonneg x y)
  rw [Channel.score, div_mul_eq_mul_div₀, le_div_iff₀ (M.mass_pos hp x)]
  calc
    _ = ((1 - h) * M.mass p x) * (M.mass q x * (M.mean q x - M.mean p x)^2) := by ring
    _ ≤ M.mass q x * (M.mass q x * (M.mean q x - M.mean p x)^2) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (M.mass_pos hq x).le (sq_nonneg _))
    _ = (M.mass q x * (M.mean q x - M.mean p x))^2 := by ring
    _ = _ := by rw [row_shift M p q z t hp hq he x]; ring

/-- A single menu at the Bayes table controls every tangent direction. -/
theorem maskingMenu [DecidableEq X] (M : Channel Y X) {C : ℝ} {T : ℕ}
    (hC : 0 ≤ C) (f : Y → Table X → ℝ) (queries : LocalReads f T)
    (hg : Global M f C) (p : Y → ℝ) (hp : Interior p) (u : Y) :
    ∃ Q : Finset X, Q.card ≤ T ∧ ∀ z : Y → ℝ, ∑ y, z y = 0 →
      p u * (z u)^2 ≤ C * ∑ x ∈ Q, M.score p z x := by
  obtain ⟨Q, hcard, replay⟩ := queries u (M.bayes p hp)
  refine ⟨Q, hcard, ?_⟩
  intro z hz
  let v := p u * (z u)^2
  let w := C * ∑ x ∈ Q, M.score p z x
  have hw : 0 ≤ w := mul_nonneg hC (sum_nonneg fun x _ =>
    div_nonneg (sq_nonneg _) (M.mass_pos hp x).le)
  by_contra hbad
  obtain ⟨h, hh, hh1, hgap⟩ := margin (v := v) hw (lt_of_not_ge hbad)
  obtain ⟨t, q, ht, hq, he, hmin⟩ := perturb p z hp hz hh hh1
  have hk := (sub_pos.mpr hh1).le
  have hmask := masked_bound M hg p hp u Q replay q hq
  have hbound : (1 - h)^2 * v * t^2 ≤ w * t^2 := by
    calc
      _ = (1 - h) * (((1 - h) * p u) * (p u - q u)^2) := by
        dsimp [v]
        rw [he u]
        ring
      _ ≤ (1 - h) * (q u * (p u - q u)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hmin u) (sq_nonneg _)) hk
      _ ≤ (1 - h) * (C * ∑ x ∈ Q, M.mass q x * (M.mean p x - M.mean q x)^2) :=
        mul_le_mul_of_nonneg_left hmask hk
      _ = C * ∑ x ∈ Q, (1 - h) * (M.mass q x * (M.mean p x - M.mean q x)^2) := by
        rw [mul_left_comm, mul_sum (s := Q) (a := 1 - h)]
      _ ≤ C * ∑ x ∈ Q, M.score p z x * t^2 := mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => row_bound M p q z t h hp hq he hmin x) hC
      _ = w * t^2 := by rw [← sum_mul, ← mul_assoc]
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hgap (pow_pos ht 2))

theorem masking [DecidableEq X] (M : Channel Y X) {C : ℝ} {T : ℕ} (hC : 0 ≤ C)
    (f : Y → Table X → ℝ) (queries : LocalReads f T) (hg : Global M f C) :
    Fisher M C T := by
  intro p hp u z hz
  obtain ⟨Q, hcard, h⟩ := maskingMenu M hC f queries hg p hp u
  exact ⟨Q, hcard, h z hz⟩

end Langford
end

/- Part 10: Cycle -/

/-!
Returning finite-state oracles. All required machines have finite read
tables and only finitely many exceptional input symbols. Symbols may carry
exact real-valued targets. A common terminal state can also be the initial
state whenever training starts with an emission.
-/
noncomputable section
open Finset
namespace Langford
variable {H X Y I : Type}

structure StateOracle (H X : Type) where
  State : Type
  finite : Fintype State
  start : State
  step : State → H → State
  read : State → Table X
  small : ∀ s, FiniteTable (read s)
  symbols : ∃ W : Finset H, ∀ s a b, a ∉ W → b ∉ W → step s a = step s b

namespace StateOracle

variable (m : StateOracle H X)

noncomputable def after (h : List H) : m.State := h.foldl m.step m.start
noncomputable def policy : Policy H X := fun h => m.read (m.after h)

theorem after_snoc (h : List H) (x : H) :
    m.after (h ++ [x]) = m.step (m.after h) x := by
  simp [after]

theorem after_return {h : List H} (ret : m.after h = m.start) (k : List H) :
    m.after (h ++ k) = m.after k := by
  unfold after at ret ⊢
  rw [List.foldl_append, ret]

/-- Appending another experiment after an exact return reproduces that
experiment's transcript. This also covers all interleaved and trailing reads. -/
theorem run_after_return {h : List H} (ret : m.after h = m.start) (P : Train H X) :
    P.run m.policy h = h ++ P.run m.policy [] := by
  suffices aux : ∀ k, P.run m.policy (h ++ k) = h ++ P.run m.policy k by
    simpa using aux []
  induction P with
  | stop => intro k; rfl
  | emit a next ih =>
    intro k
    rw [Train.run, Train.run, List.append_assoc]
    exact ih _
  | read x next ih =>
    intro k
    have eq : m.policy (h ++ k) = m.policy k := congrArg m.read (m.after_return ret k)
    rw [Train.run, Train.run, eq]
    exact ih _ _

end StateOracle

theorem FinitePolicy.table {o : Policy H X} (ho : FinitePolicy o) (h : List H) :
    FiniteTable (o h) := by
  obtain ⟨_, V, hv⟩ := ho
  exact ⟨V, fun x hx => hv h x (Or.inr hx)⟩

theorem Train.replay_segment (P : Train H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ k, h <+: k → k <+: P.run o h → o' k = o k) :
    P.run o' h = P.run o h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih =>
    exact ih (h ++ [a]) (fun k ph pk => agree k ((List.prefix_append _ _).trans ph) pk)
  | read x next ih =>
    have eh := agree h (List.prefix_refl h) ((next (o h x)).extends_history o h)
    rw [Train.run, Train.run, eh]
    exact ih _ _ agree

private theorem snoc_induction {R : List H → Prop} (h : List H) (nil : R [])
    (snoc : ∀ k x, R k → R (k ++ [x])) : R h := by
  suffices aux : ∀ k : List H, R k.reverse by simpa using aux h.reverse
  intro k
  induction k with
  | nil => exact nil
  | cons x k ih => simpa only [List.reverse_cons] using snoc k.reverse x ih

/-- Construct one machine for a finite family of designated paths. The state
is a stored prefix or a single distinguished state. Reaching length l moves
to the distinguished state. It is also the start for the cyclic variant. -/
theorem machine_on_paths [Fintype I] (a : I → List H) (l : ℕ) (hl : 0 < l)
    (o : Policy H X) (ho : FinitePolicy o) (b : Table X) (hb : FiniteTable b)
    (cyclic : Bool) :
    ∃ (m : StateOracle H X) (s : m.State), m.read s = b ∧ (cyclic = true → s = m.start) ∧
      (∀ q x, m.read q x = b x ∨ ∃ k, m.read q x = o k x) ∧
      ∀ i h, h <+: a i →
        ((cyclic = false ∨ 0 < h.length) → h.length < l → m.policy h = o h) ∧
        (h.length = l → m.after h = s) := by
  classical
  let U := insert ([] : List H) (univ.biUnion (fun i =>
    (range l).image (fun n => (a i).take n)))
  let W := univ.biUnion (fun i => (a i).toFinset)
  have mem (i : I) (h : List H) (ph : h <+: a i) (lt : h.length < l) : h ∈ U :=
    mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨i, mem_univ _,
      mem_image.mpr ⟨h.length, mem_range.mpr lt, (List.prefix_iff_eq_take.mp ph).symm⟩⟩))
  have symbol (k : List H) (x : H) (hx : k ++ [x] ∈ U) : x ∈ W := by
    rcases mem_insert.mp hx with bad | inside
    · simp at bad
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp inside
    obtain ⟨n, _, he⟩ := mem_image.mp hi
    have ph : k ++ [x] <+: a i := he ▸ List.take_prefix n (a i)
    exact mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr (ph.mem (by simp))⟩
  let root : U := ⟨[], mem_insert_self _ _⟩
  let history : Option U → List H := fun s => (s.getD root).val
  let step : Option U → H → Option U := fun s x =>
    if h : history s ++ [x] ∈ U then some ⟨history s ++ [x], h⟩ else none
  let reply : Option U → Table X := fun s => match s with
    | none => b
    | some k => o k.val
  have small : ∀ s, FiniteTable (reply s) := by
    intro s
    cases s with
    | none => exact hb
    | some k => exact ho.table k.val
  have outside (s : Option U) (x : H) (hx : x ∉ W) : step s x = none := by
    have h : history s ++ [x] ∉ U := fun eq => hx (symbol _ _ eq)
    simp only [step, dif_neg h]
  have complete : ∀ s : Option U, s ∈ insert none (U.attach.image some) := by
    intro s
    cases s <;> simp
  let m : StateOracle H X :=
    { State := Option U
      finite := ⟨insert none (U.attach.image some), complete⟩
      start := if cyclic then none else some root
      step := step
      read := reply
      small := small
      symbols := ⟨W, fun s x y hx hy => (outside s x hx).trans (outside s y hy).symm⟩ }
  have short (h : List H) (hu : h ∈ U) : h.length < l := by
    rcases mem_insert.mp hu with rfl | inside
    · exact hl
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp inside
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) (mem_range.mp hn)
  refine ⟨m, none, rfl, ?_, ?_, ?_⟩
  · intro eq
    change none = if cyclic then none else some root
    rw [if_pos eq]
  · intro q x
    change Option U at q
    cases q with
    | none => exact Or.inl rfl
    | some k => exact Or.inr ⟨k.val, rfl⟩
  intro i h ph
  have aux (k : List H) (pk : k <+: a i) (le : k.length ≤ l) :
      (k.length < l → history (m.after k) = k ∧
        ((cyclic = false ∨ 0 < k.length) → m.policy k = o k)) ∧
      (k.length = l → m.after k = none) := by
    induction k using snoc_induction with
    | nil =>
      constructor
      · intro _
        have start : m.after [] = if cyclic then none else some root := rfl
        rw [StateOracle.policy, start]
        cases cyclic <;> simp [history, root, m, reply]
      · intro eq
        exact False.elim (Nat.ne_of_gt hl eq.symm)
    | snoc k x ih =>
      have lt : k.length < l := by simpa using le
      have prev := (ih ((List.prefix_append k [x]).trans pk) lt.le).1 lt
      have st : m.after (k ++ [x]) =
          if h : k ++ [x] ∈ U then some (⟨k ++ [x], h⟩ : U) else none := by
        rw [StateOracle.after_snoc]
        change step (m.after k) x = _
        dsimp only [step]
        rw [prev.1]
      constructor
      · intro lt'
        rw [StateOracle.policy, st, dif_pos (mem i _ pk lt')]
        exact ⟨rfl, fun _ => rfl⟩
      · intro eq
        have out : k ++ [x] ∉ U := fun hin => (Nat.ne_of_lt (short _ hin)) eq
        rw [st, dif_neg out]
  exact ⟨fun ok lt => ((aux h ph lt.le).1 lt).2 ok, fun eq => (aux h ph eq.le).2 eq⟩

theorem Train.realize_machine (P : Train H X) (o : Policy H X) (ho : FinitePolicy o) :
    ∃ m : StateOracle H X, (∀ q x, ∃ k, m.read q x = o k x) ∧
      P.run m.policy [] = P.run o [] := by
  obtain ⟨m, _, _, _, values, rep⟩ :=
    machine_on_paths (fun _ : Unit => P.run o []) ((P.run o []).length + 1)
      (Nat.succ_pos _) o ho (o []) (ho.table []) false
  refine ⟨m, ?_, ?_⟩
  · intro q x
    exact (values q x).elim (fun eq => ⟨[], eq⟩) id
  · apply Train.replay_segment
    intro h _ ph
    exact (rep () h ph).1 (Or.inl rfl) (Nat.lt_succ_of_le ph.length_le)

noncomputable def TrainsFirst (P : Y → Training X) : Prop :=
  ∀ y, ∃ a next, P y = Train.emit a next

noncomputable def MachineTrainBudget (P : Y → Training X) (T : ℕ) : Prop :=
  ∀ y (m : StateOracle (X × UnitVal) X),
    0 < ((P y).run m.policy []).length ∧ ((P y).run m.policy []).length ≤ T

variable {P : Y → Training X} {d : Y → Decoder X} {T : ℕ} {C : ℝ}

theorem MachineTrainBudget.finite (bound : MachineTrainBudget P T) : FiniteTrainBudget P T := by
  intro y o ho
  obtain ⟨m, _, eq⟩ := (P y).realize_machine o ho
  rw [← eq]
  exact bound y m

theorem machineTrainBudget_iff : MachineTrainBudget P T ↔ FiniteTrainBudget P T :=
  ⟨MachineTrainBudget.finite, fun bound y m => bound.all y m.policy⟩

/-- Replay a whole common-table experiment on one finite machine. The second
variant, with cyclic = true, requires an emission before the first read.
Each reply of the machine is copied from one of the original tables. -/
theorem replay_machine_experiment [Fintype I] (e : I → Y) (o : Policy (X × UnitVal) X)
    (a : I → Record X) (l : ℕ) (b : Table X) (ho : FinitePolicy o) (hb : FiniteTable b)
    (hl : 0 < l) (endpoints : ∀ i, (P (e i)).run o [] = a i ∧
      (a i).length = l ∧ o (a i) = b)
    (cyclic : Bool) (first : cyclic = true → TrainsFirst P) :
    ∃ (m : StateOracle (X × UnitVal) X) (s : m.State), m.read s = b ∧
      (cyclic = true → s = m.start) ∧
      (∀ q x, m.read q x = b x ∨ ∃ k, m.read q x = o k x) ∧
      ∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s := by
  obtain ⟨m, s, out, reset, vals, rep⟩ := machine_on_paths a l hl o ho b hb cyclic
  refine ⟨m, s, out, reset, vals, ?_⟩
  intro i
  obtain ⟨run, len, final⟩ := endpoints i
  have ret := (rep i (a i) (List.prefix_refl _)).2 len
  have agree (h : Record X) (ph : h <+: a i) (ok : cyclic = false ∨ 0 < h.length) :
      m.policy h = o h := by
    rcases (ph.length_le.trans len.le).lt_or_eq with lt | eq
    · exact (rep i h ph).1 ok lt
    · rw [ph.eq_of_length (eq.trans len.symm), StateOracle.policy, ret, out, final]
  refine ⟨Eq.trans ?_ run, len, ret⟩
  rcases (show cyclic = false ∨ cyclic = true by cases cyclic <;> simp) with hc | hc
  · apply Train.replay_segment
    intro h _ ph
    exact agree h (run ▸ ph) (Or.inl hc)
  · obtain ⟨x, next, eq⟩ := first hc (e i)
    rw [eq, Train.run] at run
    rw [eq, Train.run, Train.run]
    apply Train.replay_segment
    intro h start ph
    exact agree h (run ▸ ph) (Or.inr (lt_of_lt_of_le (by simp) start.length_le))

variable [DecidableEq X]

/-- Only experiments ending in one identical machine state on their support. -/
noncomputable def MachineGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (m : StateOracle (X × UnitVal) X) (a : I → Record X) (l : ℕ) (s : m.State),
      0 < l → (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.binaryRisk a p (m.read s)

/-- The entire machine state returns to the initial state after each label. -/
noncomputable def CyclicGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (m : StateOracle (X × UnitVal) X) (a : I → Record X) (l : ℕ),
      0 < l → (∀ i, (P (e i)).run m.policy [] = a i ∧
        (a i).length = l ∧ m.after (a i) = m.start) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read m.start)) : ℝ) - p i)^2 ≤
          C * Record.binaryRisk a p (m.read m.start)

theorem MachineGuarantee.finite (risk : MachineGuarantee P d C) :
    FiniteGuarantee P d C := by
  intro I _ e he o a l b ho hb hl endpoints p hp
  obtain ⟨m, s, out, _, _, ends⟩ :=
    replay_machine_experiment e o a l b ho hb hl endpoints false (by simp)
  have bound := risk I e he m a l s hl ends p hp
  rw [out] at bound
  exact bound

theorem CyclicGuarantee.finite (risk : CyclicGuarantee P d C) (first : TrainsFirst P) :
    FiniteGuarantee P d C := by
  intro I _ e he o a l b ho hb hl endpoints p hp
  obtain ⟨m, s, out, reset, _, ends⟩ :=
    replay_machine_experiment e o a l b ho hb hl endpoints true (fun _ => first)
  rw [reset rfl] at ends out
  have bound := risk I e he m a l hl ends p hp
  rw [out] at bound
  exact bound

theorem extract_machine_channel [Fintype Y] (risk : MachineGuarantee P d C)
    (len : MachineTrainBudget P T) (reads : FiniteReadBudget d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ LocalReads f T ∧ Global M f C :=
  extract_finite_channel risk.finite len.finite reads

theorem extract_cyclic_channel [Fintype Y] (risk : CyclicGuarantee P d C)
    (first : TrainsFirst P) (len : MachineTrainBudget P T) (reads : FiniteReadBudget d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ LocalReads f T ∧ Global M f C :=
  extract_finite_channel (risk.finite first) len.finite reads

end Langford
end

/- Part 11: DenseDefs -/

/-! Auxiliary definitions for response alphabets such as the dyadic rationals. -/
noncomputable section
open Finset
namespace Langford

variable {Y X : Type}

noncomputable def DenseReplies (D : UnitVal → Prop) : Prop :=
  D ⟨0, le_rfl, zero_le_one⟩ ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : UnitVal → UnitVal,
      (∀ a, D (r a)) ∧ (∀ a, D a → r a = a) ∧ ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε

noncomputable def ReadsOn (D : UnitVal → Prop) (f : Y → Table X → ℝ) (T : ℕ) : Prop :=
  ∀ u b, (∀ x, D (b x)) → ∃ Q : Finset X, Q.card ≤ T ∧
    ∀ b' : Table X, (∀ x, D (b' x)) → (∀ x ∈ Q, b' x = b x) → f u b' = f u b

noncomputable def GlobalOn [Fintype Y] [Fintype X] (D : UnitVal → Prop) (M : Channel Y X)
    (f : Y → Table X → ℝ) (C : ℝ) : Prop :=
  ∀ p : Y → ℝ, Interior p → ∀ b : Table X, (∀ x, D (b x)) →
    ∑ u, p u * (f u b - p u)^2 ≤ C * ∑ x, M.mass p x * ((b x : ℝ) - M.mean p x)^2

end Langford
end

/- Part 12: Dyadic -/

noncomputable section
namespace Langford

/-- Binary fractions in the unit interval, with arbitrary finite precision. -/
noncomputable def Dyadic (u : UnitVal) : Prop := ∃ m n : ℕ, (u:ℝ) = (m:ℝ) / (2:ℝ)^n

private theorem nat_below {a : ℝ} (ha : 0 ≤ a) :
    ∃ m : ℕ, (m:ℝ) ≤ a ∧ a < (m:ℝ) + 1 := by
  obtain ⟨n, hn⟩ := nat_above a
  induction n with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact (not_lt.mpr ha hn).elim
  | succ n ih =>
    rcases le_or_gt (n:ℝ) a with hl | hu
    · exact ⟨n, hl, by simpa using hn⟩
    · exact ih hu

private theorem dyadic_round (n : ℕ) (u : UnitVal) :
    ∃ v : UnitVal, Dyadic v ∧ |(v:ℝ) - (u:ℝ)| ≤ 1 / (2:ℝ)^n := by
  have hd : 0 < (2:ℝ)^n := by positivity
  obtain ⟨m, hm, hm'⟩ := nat_below (mul_nonneg u.property.1 hd.le)
  have hl : (m:ℝ) / 2^n ≤ (u:ℝ) := (div_le_iff₀ hd).mpr hm
  refine ⟨⟨(m:ℝ) / 2^n, by positivity, hl.trans u.property.2⟩, ⟨m,n,rfl⟩, ?_⟩
  change |(m:ℝ) / 2^n - (u:ℝ)| ≤ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add, ← add_div]
  exact (le_div_iff₀ hd).mpr (hm'.le.trans_eq (add_comm _ _))

/-- Use one sufficiently fine grid on inputs outside the alphabet, leaving
each dyadic input unchanged even when its precision is finer than the grid. -/
theorem dense_dyadic : DenseReplies Dyadic := by
  classical
  refine ⟨⟨0,0,by simp⟩, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := nat_above (1 / ε)
  have hpow : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self)
  have hgrid : 1 / (2:ℝ)^n ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hn.trans hpow)).le
  choose r hr err using dyadic_round n
  refine ⟨fun a => if Dyadic a then a else r a, ?_, ?_, ?_⟩
  · intro a
    dsimp only
    split
    · assumption
    · exact hr a
  · exact fun _ h => if_pos h
  · intro a
    dsimp only
    split
    · simpa using hε.le
    · exact (err a).trans hgrid

end Langford
end

/- Part 13: Cuts -/

/-!
On a finite set of arbitrary real training targets, finitely many cuts with
dyadic thresholds suffice to distinguish all distinct targets. This does
not require any uniform minimum separation over different experiments.
-/

noncomputable section
open Finset
namespace Langford

/-- If the endpoints are in increasing order, rounding the midpoint to
    within a quarter of the gap gives a strictly intermediate threshold. -/
private theorem dyadic_between (a b : UnitVal) (h : (a : ℝ) < (b : ℝ)) :
    ∃ q : UnitVal, Dyadic q ∧ (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ) := by
  let m : UnitVal := ⟨((a : ℝ) + (b : ℝ)) / 2,
    by linarith only [a.property.1, b.property.1],
    by linarith only [a.property.2, b.property.2]⟩
  obtain ⟨r, hr, _, he⟩ :=
    dense_dyadic.2 (((b : ℝ) - (a : ℝ)) / 4) (by linarith only [h])
  obtain ⟨lo, hi⟩ := abs_le.mp (he m)
  refine ⟨r m, hr m, ?_⟩
  change -(((b : ℝ) - (a : ℝ)) / 4) ≤ (r m : ℝ) - ((a : ℝ) + (b : ℝ)) / 2 at lo
  change (r m : ℝ) - ((a : ℝ) + (b : ℝ)) / 2 ≤ ((b : ℝ) - (a : ℝ)) / 4 at hi
  constructor <;> linarith only [lo, hi, h]

private theorem avoid_cuts (U : Finset UnitVal) (a b : UnitVal) (h : (a : ℝ) < (b : ℝ)) :
    ∃ q : UnitVal, Dyadic q ∧ q ∉ U ∧ (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ) := by
  classical
  induction U using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨q, hd, hlo, hhi⟩ := dyadic_between a b h
    exact ⟨q, hd, by simp, hlo, hhi⟩
  | @insert t S _ ih =>
    obtain ⟨q, hd, hn, hlo, hhi⟩ := ih b h
    by_cases heq : q = t
    · subst t
      obtain ⟨q', hd', hn', hlo', hhi'⟩ := ih q hlo
      have hne : q' ≠ q := fun he => hhi'.ne (congrArg Subtype.val he)
      exact ⟨q', hd', by simp [hne, hn'], hlo', hhi'.trans hhi⟩
    · exact ⟨q, hd, by simp [heq, hn], hlo, hhi⟩

private theorem choose_cut (U : Finset UnitVal) (a b : UnitVal) :
    ∃ q : UnitVal, Dyadic q ∧ q ∉ U ∧
      ((a : ℝ) < (b : ℝ) → (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ)) := by
  by_cases h : (a : ℝ) < (b : ℝ)
  · obtain ⟨q, hd, hn, hq⟩ := avoid_cuts U a b h
    exact ⟨q, hd, hn, fun _ => hq⟩
  · obtain ⟨q, hd, hn, _⟩ := avoid_cuts U ⟨0, le_rfl, zero_le_one⟩
      ⟨1, zero_le_one, le_rfl⟩ zero_lt_one
    exact ⟨q, hd, hn, fun h' => (h h').elim⟩

/-- None of the training values lies on any selected threshold. -/
theorem separating_cuts_strict (U : Finset UnitVal) :
    ∃ V : Finset UnitVal, (∀ q ∈ V, Dyadic q) ∧
      (∀ t ∈ U, ∀ q ∈ V, t ≠ q) ∧
      (∀ a ∈ U, ∀ b ∈ U, (∀ q ∈ V, ((a : ℝ) ≤ (q : ℝ) ↔ (b : ℝ) ≤ (q : ℝ))) → a = b) := by
  classical
  choose cut hd outside between using choose_cut U
  let V := U.biUnion fun a => U.image (cut a)
  have mem (a : UnitVal) (ha : a ∈ U) (b : UnitVal) (hb : b ∈ U) : cut a b ∈ V :=
    mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hb⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨a, _, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨b, _, rfl⟩ := mem_image.mp hq'
    exact hd a b
  · intro t ht q hq heq
    obtain ⟨a, _, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨b, _, rfl⟩ := mem_image.mp hq'
    exact outside a b (heq ▸ ht)
  · intro a ha b hb same
    apply Subtype.ext
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      obtain ⟨lo, hi⟩ := between b a h
      exact (not_le.mpr hi) ((same _ (mem b hb a ha)).mpr lo.le)
    · apply le_of_not_gt
      intro h
      obtain ⟨lo, hi⟩ := between a b h
      exact (not_le.mpr hi) ((same _ (mem a ha b hb)).mp lo.le)

theorem separating_cuts (U : Finset UnitVal) :
    ∃ V : Finset UnitVal, (∀ q ∈ V, Dyadic q) ∧
      (∀ a ∈ U, ∀ b ∈ U, (∀ q ∈ V, ((a : ℝ) ≤ (q : ℝ) ↔ (b : ℝ) ≤ (q : ℝ))) → a = b) := by
  obtain ⟨V, hv, _, hsep⟩ := separating_cuts_strict U
  exact ⟨V, hv, hsep⟩

end Langford
end

/- Part 14: DenseSelection -/

/-!
Transcript selection with restricted replies. Compose each read in the
training and testing trees with a fixed map into the allowed alphabet.
Finite replay and maximal continuations can then use arbitrary auxiliary
tables. Every actual read is legal. A collision at the rounded empirical
table would imply incompatible error bounds for two distributions.
-/

noncomputable section
open Finset
namespace Langford

variable {H I X Y : Type}

noncomputable def DenseTrainBudget (D : UnitVal → Prop) (P : Y → Training X) (T : ℕ) : Prop :=
  ∀ y o, FinitePolicy o → (∀ h x, D (o h x)) →
    0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T

noncomputable def DenseReadBudget (D : UnitVal → Prop) (d : Y → Decoder X) (T : ℕ) : Prop :=
  ∀ y b, FiniteTable b → (∀ x, D (b x)) → ((d y).reads b).length ≤ T

noncomputable def DenseGuarantee [DecidableEq X] (D : UnitVal → Prop)
    (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      FinitePolicy o → FiniteTable b → (∀ h x, D (o h x)) → (∀ x, D (b x)) →
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.binaryRisk a p b

noncomputable def applyReply (r : UnitVal → UnitVal) (b : Table X) : Table X := fun x => r (b x)

noncomputable def applyPolicy (r : UnitVal → UnitVal) (o : Policy H X) : Policy H X :=
  fun h => applyReply r (o h)

noncomputable def Train.mapReply (r : UnitVal → UnitVal) : Train H X → Train H X
  | .stop => .stop
  | .emit a next => .emit a (next.mapReply r)
  | .read x next => .read x (fun v => (next (r v)).mapReply r)

noncomputable def Decoder.mapReply (r : UnitVal → UnitVal) : Decoder X → Decoder X
  | .stop a => .stop a
  | .read x next => .read x (fun v => (next (r v)).mapReply r)

theorem Train.run_mapReply (P : Train H X) (r : UnitVal → UnitVal) (o : Policy H X)
    (h : List H) : (P.mapReply r).run o h = P.run (applyPolicy r o) h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih (h ++ [a])
  | read x next ih => exact ih (r (o h x)) h

theorem Decoder.eval_mapReply (d : Decoder X) (r : UnitVal → UnitVal) (b : Table X) :
    (d.mapReply r).eval b = d.eval (applyReply r b) := by
  induction d with
  | stop => rfl
  | read x next ih => exact ih (r (b x))

theorem Decoder.reads_mapReply (d : Decoder X) (r : UnitVal → UnitVal) (b : Table X) :
    (d.mapReply r).reads b = d.reads (applyReply r b) := by
  induction d with
  | stop => rfl
  | read x next ih => exact congrArg (List.cons x) (ih (r (b x)))

variable {D : UnitVal → Prop} {P : Y → Training X} {d : Y → Decoder X} {T : ℕ} {C : ℝ}
variable {r : UnitVal → UnitVal}

theorem FiniteTable.applyReply {b : Table X} (hb : FiniteTable b)
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩) :
    FiniteTable (Langford.applyReply r b) := by
  obtain ⟨V, hv⟩ := hb
  refine ⟨V, ?_⟩
  intro x hx
  have eq : b x = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (hv x hx)
  simp only [Langford.applyReply, eq, hz]

theorem FinitePolicy.applyPolicy {o : Policy H X} (ho : FinitePolicy o)
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩) :
    FinitePolicy (Langford.applyPolicy r o) := by
  obtain ⟨U, V, huv⟩ := ho
  refine ⟨U, V, ?_⟩
  intro h x hx
  have eq : o h x = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (huv h x hx)
  simp only [Langford.applyPolicy, applyReply, eq, hz]

theorem DenseTrainBudget.mapped (len : DenseTrainBudget D P T) (hr : ∀ a, D (r a))
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩) :
    FiniteTrainBudget (fun y => (P y).mapReply r) T := by
  intro y o ho
  rw [Train.run_mapReply]
  exact len y _ (ho.applyPolicy hz) (fun _ _ => hr _)

theorem DenseReadBudget.mapped (reads : DenseReadBudget D d T) (hr : ∀ a, D (r a))
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩) :
    FiniteReadBudget (fun y => (d y).mapReply r) T := by
  intro y b hb
  rw [Decoder.reads_mapReply]
  exact reads y _ (hb.applyReply hz) (fun _ => hr _)

variable [DecidableEq X]

/-- Arbitrary auxiliary policies can be replayed on one finite rectangle.
    Regret is evaluated at the mapped table seen by the original routines. -/
theorem DenseGuarantee.mapped (risk : DenseGuarantee D P d C) (hr : ∀ a, D (r a))
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    [Fintype I] (e : I → Y) (he : Function.Injective e)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X)
    (hl : 0 < l) (ends : ∀ i, ((P (e i)).mapReply r).run o [] = a i ∧
      (a i).length = l ∧ o (a i) = b)
    (p : I → ℝ) (hp : Interior p) :
    ∑ i, p i * (((((d (e i)).mapReply r).eval b) : ℝ) - p i)^2 ≤
      C * Record.binaryRisk a p (applyReply r b) := by
  obtain ⟨o', b', ho', hb', ends', eval_eq, rows_eq⟩ :=
    replay_finite_experiment (P := fun y => (P y).mapReply r)
      (fun y => (d y).mapReply r) e o a l b ends
  have same (i : I) : (P (e i)).run (applyPolicy r o') [] = a i ∧
      (a i).length = l ∧ applyPolicy r o' (a i) = applyReply r b' := by
    obtain ⟨run, len, final⟩ := ends' i
    exact ⟨(Train.run_mapReply _ _ _ _).symm.trans run, len, congrArg (applyReply r) final⟩
  have loss : Record.binaryRisk a p (applyReply r b') = Record.binaryRisk a p (applyReply r b) := by
    apply sum_congr rfl
    intro x hx
    simp only [applyReply, rows_eq x hx]
  have h := risk I e he (applyPolicy r o') a l (applyReply r b') (ho'.applyPolicy hz)
    (hb'.applyReply hz) (fun _ _ => hr _) (fun _ => hr _) hl same p hp
  simp only [← Decoder.eval_mapReply, eval_eq, loss] at h
  exact h

namespace Record

/-- At a common record, all positive labels induce the very same binary law. -/
theorem rounded_empirical [Fintype I] (h : Record X) (hl : 0 < h.length)
    (p : I → ℝ) (hp : Interior p) {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε) :
    binaryRisk (fun _ : I => h) p (applyReply r (empirical h)) ≤ ε^2 := by
  let a := fun _ : I => h
  obtain ⟨j, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by
    rw [hp.2]; exact one_ne_zero)
  have hsum : ∑ x ∈ unionRows a, freq h x = 1 := by
    rw [← sum_coe_sort]
    exact (channel a (fun _ => hl)).col j
  calc
    _ ≤ ∑ x ∈ unionRows a, freq h x * ε^2 := by
      apply sum_le_sum
      intro x _
      simp only [mass, firstMoment, ← mul_sum, hp.2, mul_one]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((he (empirical h x)).trans (le_abs_self _)))
        ((bounds h x).1.trans (bounds h x).2)
    _ = ε^2 := by rw [← sum_mul, hsum, one_mul]

end Record

theorem DenseGuarantee.error_at_common_history (risk : DenseGuarantee D P d C) (hc : 0 ≤ C)
    (hr : ∀ a, D (r a)) (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε)
    [Fintype I] (e : I → Y) (inj : Function.Injective e) (h : Record X) (hl : 0 < h.length)
    (same : ∀ i, ((P (e i)).mapReply r).run Record.empirical [] = h)
    (p : I → ℝ) (hp : Interior p) (j : I) :
    p j * (((((d (e j)).mapReply r).eval (Record.empirical h)) : ℝ) - p j)^2 ≤ C * ε^2 := by
  have bound := risk.mapped hr hz e inj Record.empirical (fun _ => h) h.length (Record.empirical h)
    hl (fun i => ⟨same i, rfl, rfl⟩) p hp
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_left
    (Record.rounded_empirical h hl p hp he) hc))
  exact single_le_sum
    (f := fun i => p i * (((((d (e i)).mapReply r).eval (Record.empirical h)) : ℝ) - p i)^2)
    (fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)) (mem_univ j)

theorem DenseGuarantee.rounded_injective (risk : DenseGuarantee D P d C) (hc : 0 ≤ C)
    (hr : ∀ a, D (r a)) (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε) (small : 6 * C * ε^2 < 1/4)
    (pos : ∀ y, 0 < (((P y).mapReply r).run Record.empirical []).length) :
    Function.Injective (fun y => ((P y).mapReply r).run Record.empirical []) := by
  intro y z eq
  by_contra ne
  let h := ((P y).mapReply r).run Record.empirical []
  let v : ℝ := ((d y).mapReply r).eval (Record.empirical h)
  have point : 1 * (v - 1)^2 ≤ C * ε^2 :=
    risk.error_at_common_history hc hr hz he (fun _ : Unit => y)
      (fun _ _ _ => Subsingleton.elim _ _) h (pos y) (fun _ => rfl)
      (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩ ()
  let e := fun i : Bool => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, ((P (e i)).mapReply r).run Record.empirical [] = h := by
    intro i
    cases i
    · exact eq.symm
    · exact rfl
  have fair : 1/2 * (v - 1/2)^2 ≤ C * ε^2 :=
    risk.error_at_common_history hc hr hz he e inj h (pos y) same
      (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩ true
  linarith only [point, fair, small, sq_nonneg ((v - 1) + (v - 1/2))]

theorem applyReply_extend (dense : DenseReplies D) (fixes : ∀ a, D a → r a = a)
    (t : Finset X) (b : Table t) (hb : ∀ x, D (b x)) :
    applyReply r (Record.extend t b) = Record.extend t b := by
  funext x
  apply fixes
  by_cases hx : x ∈ t
  · simp only [Record.extend, dif_pos hx]
    exact hb _
  · simp only [Record.extend, dif_neg hx]
    exact dense.1

theorem collision_margin (hc : 0 ≤ C) :
    6 * C * (1 / (16 * (1 + C)))^2 < 1/4 := by
  rw [div_pow, one_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hc, sq_nonneg C]

/-- The only procedures tested are finite policies and finite tables with
    entries in D. A single rounding map suffices for the entire selection.
    It disappears from the terminal replies because it fixes all of D. -/
theorem extract_dense_channel [Fintype Y] (D : UnitVal → Prop) (dense : DenseReplies D)
    (hc : 0 ≤ C) (risk : DenseGuarantee D P d C) (len : DenseTrainBudget D P T)
    (reads : DenseReadBudget D d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ ReadsOn D f T ∧ GlobalOn D M f C := by
  obtain ⟨r, hr, fixes, approx⟩ := dense.2 (1 / (16 * (1 + C))) (by positivity)
  have hz := fixes _ dense.1
  have lens := (len.mapped hr hz).all
  have bounds := (reads.mapped hr hz).all
  let pr := fun y => (P y).mapReply r
  let dr := fun y => (d y).mapReply r
  obtain ⟨s, g, l, size, hl, realize⟩ :=
    select_paths (fun y o => (pr y).run o []) lens (Train.causal pr) Record.empirical
      (risk.rounded_injective hc hr hz approx (collision_margin hc) (fun y => (lens y _).1))
  let a : s → Record X := fun i => g i.val
  have limits (i : s) : 0 < (a i).length ∧ (a i).length ≤ T := by
    obtain ⟨o, ho⟩ := realize (fun _ => ⟨0, le_rfl, zero_le_one⟩)
    change 0 < (g i.val).length ∧ (g i.val).length ≤ T
    rw [← (ho i.val i.property).1]
    exact lens i.val o
  let t := Record.unionRows a
  let hp := fun i => (limits i).1
  let f := fun (i : s) (b : Table X) => ((dr i.val).eval b : ℝ)
  refine ⟨s, t, Record.channel a hp, (fun i b => f i (Record.extend t b)), size,
    Record.channel_degree a hp (fun i => (limits i).2), ?_, ?_⟩
  · have hf : LocalReads f T :=
      Decoder.localReads (fun i : s => dr i.val) (fun i b => bounds i.val b)
    intro u b _
    obtain ⟨Q, small, replay⟩ := Record.extend_reads f hf t u b
    exact ⟨Q, small, fun b' _ => replay b'⟩
  · intro p hpos b hb
    obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, p j ≠ 0 by
      rw [hpos.2]; exact one_ne_zero)
    have pos : 0 < l := (hp i).trans_eq (hl i.val i.property)
    obtain ⟨o, ho⟩ := realize (Record.extend t b)
    have hg := risk.mapped hr hz (I := s) Subtype.val Subtype.val_injective o a l
      (Record.extend t b) pos
      (fun j => ⟨(ho j.val j.property).1, hl j.val j.property, (ho j.val j.property).2⟩) p hpos
    rw [applyReply_extend dense fixes t b hb, Record.channel_risk a hp p b] at hg
    exact hg

end Langford
end

/- Part 15: DenseCycle -/

/-!
Finite-state endpoint tests for a restricted reply alphabet. The machine
simulation copies its replies exactly. Density enters only at extraction.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y I : Type}

noncomputable def DenseMachineTrainBudget (D : UnitVal → Prop) (P : Y → Training X) (T : ℕ) : Prop :=
  ∀ y (m : StateOracle (X × UnitVal) X), (∀ q x, D (m.read q x)) →
    0 < ((P y).run m.policy []).length ∧ ((P y).run m.policy []).length ≤ T

variable {D : UnitVal → Prop} {cyclic : Bool} {P : Y → Training X}
  {d : Y → Decoder X} {C : ℝ} {T : ℕ}

theorem DenseMachineTrainBudget.finite (len : DenseMachineTrainBudget D P T) :
    DenseTrainBudget D P T := by
  intro y o ho legal
  obtain ⟨m, values, eq⟩ := (P y).realize_machine o ho
  rw [← eq]
  apply len y m
  intro q x
  obtain ⟨k, hk⟩ := values q x
  rw [hk]
  exact legal k x

/-- Terminal and intermediate replies on every state belong to D, including
states reached only by inputs outside the selected support. -/
theorem replay_machine_on [Fintype I] (e : I → Y) (o : Policy (X × UnitVal) X)
    (a : I → Record X) (l : ℕ) (b : Table X) (ho : FinitePolicy o) (hb : FiniteTable b)
    (legal : ∀ h x, D (o h x)) (legalB : ∀ x, D (b x)) (hl : 0 < l)
    (endpoints : ∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b)
    (cyclic : Bool) (first : cyclic = true → TrainsFirst P) :
    ∃ (m : StateOracle (X × UnitVal) X) (s : m.State), m.read s = b ∧
      (cyclic = true → s = m.start) ∧ (∀ q x, D (m.read q x)) ∧
      ∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s := by
  obtain ⟨m, s, out, reset, values, ends⟩ :=
    replay_machine_experiment e o a l b ho hb hl endpoints cyclic first
  refine ⟨m, s, out, reset, ?_, ends⟩
  intro q x
  rcases values q x with eq | ⟨k, eq⟩
  · rw [eq]
    exact legalB x
  · rw [eq]
    exact legal k x

variable [DecidableEq X]

/-- When cyclic is false, a common terminal machine state suffices. When
true, the experiment must return to the initial state after each label. -/
noncomputable def DenseMachineGuarantee (D : UnitVal → Prop) (cyclic : Bool)
    (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (m : StateOracle (X × UnitVal) X) (a : I → Record X) (l : ℕ) (s : m.State),
      (∀ q x, D (m.read q x)) → (cyclic = true → s = m.start) →
      0 < l → (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.binaryRisk a p (m.read s)

theorem DenseMachineGuarantee.finite (risk : DenseMachineGuarantee D cyclic P d C)
    (first : cyclic = true → TrainsFirst P) : DenseGuarantee D P d C := by
  intro I _ e he o a l b ho hb legal legalB hl endpoints p hp
  obtain ⟨m, s, out, reset, values, ends⟩ :=
    replay_machine_on e o a l b ho hb legal legalB hl endpoints cyclic first
  have bound := risk I e he m a l s values reset hl ends p hp
  rw [out] at bound
  exact bound

theorem extract_dense_machine_channel [Fintype Y] (D : UnitVal → Prop) (cyclic : Bool)
    (dense : DenseReplies D) (hc : 0 ≤ C) (risk : DenseMachineGuarantee D cyclic P d C)
    (first : cyclic = true → TrainsFirst P) (len : DenseMachineTrainBudget D P T)
    (reads : DenseReadBudget D d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ ReadsOn D f T ∧ GlobalOn D M f C :=
  extract_dense_channel D dense hc (risk.finite first) len.finite reads

end Langford
end

/- Part 16: Grid -/

/-!
Finite-state machines whose training transitions see a finite feature code
and finitely many comparison bits. The input targets are arbitrary reals in
the unit interval. A simulated experiment uses cuts avoiding every observed
target, so none of its target comparisons are ties.
-/
noncomputable section
open Finset
namespace Langford

variable {X S I Y : Type}

/-- An unlisted feature produces the one default symbol, independently of
the emitted target. The step table receives no other information. -/
abbrev GridToken (W : Finset X) (V : Finset UnitVal) :=
  Option (↥W × (↥V → Bool))

noncomputable def gridToken [DecidableEq X] (W : Finset X) (V : Finset UnitVal) (a : X × UnitVal) :
    GridToken W V :=
  if h : a.1 ∈ W then
    some (⟨a.1, h⟩, fun q => decide ((a.2 : ℝ) ≤ (q.val : ℝ)))
  else none

structure GridOracle (X S : Type) where
  finite : Fintype S
  start : S
  features : Finset X
  cuts : Finset UnitVal
  dyadic : ∀ q ∈ cuts, Dyadic q
  step : S → GridToken features cuts → S
  read : S → Table X
  small : ∀ s, FiniteTable (read s)
  legal : ∀ s x, Dyadic (read s x)

namespace GridOracle

variable (m : GridOracle X S)

noncomputable def tieFree (h : Record X) : Prop := ∀ a ∈ h, ∀ q ∈ m.cuts, a.2 ≠ q

variable [DecidableEq X]

noncomputable def update (s : S) (a : X × UnitVal) : S := m.step s (gridToken m.features m.cuts a)
noncomputable def after (h : Record X) : S := h.foldl m.update m.start
noncomputable def policy : Policy (X × UnitVal) X := fun h => m.read (m.after h)

theorem after_return {h : Record X} (ret : m.after h = m.start) (k : Record X) :
    m.after (h ++ k) = m.after k := by
  unfold after at ret ⊢
  rw [List.foldl_append, ret]

end GridOracle

variable [DecidableEq X]

/-- Compile the transitions on the finite set of relevant symbols into an
ordinary table of transitions on feature codes and dyadic comparison bits. -/
theorem grid_on_symbols (m : StateOracle (X × UnitVal) X)
    (legal : ∀ q x, Dyadic (m.read q x)) (U : Finset (X × UnitVal)) :
    ∃ g : GridOracle X m.State, g.start = m.start ∧ g.read = m.read ∧
      (∀ s a, a ∈ U → g.update s a = m.step s a) ∧
      (∀ a ∈ U, ∀ q ∈ g.cuts, a.2 ≠ q) := by
  classical
  let W := U.image Prod.fst
  obtain ⟨V, hd, strict, sep⟩ := separating_cuts_strict (U.image Prod.snd)
  have inj (a : X × UnitVal) (ha : a ∈ U) (b : X × UnitVal) (hb : b ∈ U)
      (same : gridToken W V a = gridToken W V b) : a = b := by
    have xa : a.1 ∈ W := mem_image_of_mem _ ha
    have xb : b.1 ∈ W := mem_image_of_mem _ hb
    simp only [gridToken, dif_pos xa, dif_pos xb, Option.some.injEq, Prod.mk.injEq] at same
    refine Prod.ext (congrArg Subtype.val same.1) ?_
    apply sep _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    intro q hq
    exact decide_eq_decide.mp (congrFun same.2 ⟨q, hq⟩)
  let step (s : m.State) (t : GridToken W V) :=
    if p : ∃ a ∈ U, gridToken W V a = t then m.step s (Classical.choose p) else m.start
  let g : GridOracle X m.State :=
    { finite := m.finite
      start := m.start
      features := W
      cuts := V
      dyadic := hd
      step := step
      read := m.read
      small := m.small
      legal := legal }
  refine ⟨g, rfl, rfl, ?_, fun _ ha => strict _ (mem_image_of_mem _ ha)⟩
  intro s a ha
  have p : ∃ b ∈ U, gridToken W V b = gridToken W V a := ⟨a, ha, rfl⟩
  have spec := Classical.choose_spec p
  have eq := inj _ spec.1 a ha spec.2
  change step s (gridToken W V a) = _
  simp only [step, dif_pos p, eq]

theorem fold_agrees {A : Type} (f g : S → A → S) (s : S) (h : List A)
    (agree : ∀ q a, a ∈ h → f q a = g q a) : h.foldl f s = h.foldl g s := by
  induction h generalizing s with
  | nil => rfl
  | cons a h ih =>
    rw [List.foldl_cons, List.foldl_cons, agree s a (by simp)]
    apply ih
    exact fun q x hx => agree q x (List.mem_cons_of_mem _ hx)

/-- A single grid works for every path in the finite experiment. It keeps
the same state type, initial state and read function, and preserves the
terminal state of every training invocation. -/
theorem realize_grid_experiment [Fintype I] (P : I → Training X)
    (m : StateOracle (X × UnitVal) X) (legal : ∀ q x, Dyadic (m.read q x)) :
    ∃ g : GridOracle X m.State, g.start = m.start ∧ g.read = m.read ∧
      ∀ i, (P i).run g.policy [] = (P i).run m.policy [] ∧
        g.after ((P i).run m.policy []) = m.after ((P i).run m.policy []) ∧
        g.tieFree ((P i).run m.policy []) := by
  classical
  let U := univ.biUnion (fun i => ((P i).run m.policy []).toFinset)
  have mem (i : I) (a : X × UnitVal) (ha : a ∈ (P i).run m.policy []) : a ∈ U :=
    mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr ha⟩
  obtain ⟨g, start, read, steps, strict⟩ := grid_on_symbols m legal U
  refine ⟨g, start, read, ?_⟩
  intro i
  have states (h : Record X) (ph : h <+: (P i).run m.policy []) : g.after h = m.after h := by
    rw [GridOracle.after, StateOracle.after, start]
    exact fold_agrees _ _ _ _ (fun q a ha => steps q a (mem i a (ph.mem ha)))
  refine ⟨?_, states _ (List.prefix_refl _), fun a ha => strict a (mem i a ha)⟩
  apply Train.replay_segment
  intro h _ ph
  rw [GridOracle.policy, StateOracle.policy, states h ph, read]

noncomputable def GridTrainBudget (P : Y → Training X) (T : ℕ) : Prop :=
  ∀ y (S : Type) (m : GridOracle X S),
    0 < ((P y).run m.policy []).length ∧ ((P y).run m.policy []).length ≤ T

noncomputable def GridGuarantee (cyclic : Bool) (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (S : Type) (m : GridOracle X S) (a : I → Record X) (l : ℕ) (s : S),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧
        m.after (a i) = s ∧ m.tieFree (a i)) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.binaryRisk a p (m.read s)

variable {P : Y → Training X} {d : Y → Decoder X} {C : ℝ} {T : ℕ} {cyclic : Bool}

theorem GridTrainBudget.machine (len : GridTrainBudget P T) :
    DenseMachineTrainBudget Dyadic P T := by
  intro y m legal
  obtain ⟨g, _, _, rep⟩ := realize_grid_experiment (fun _ : Unit => P y) m legal
  rw [← (rep ()).1]
  exact len y _ g

theorem GridGuarantee.machine (risk : GridGuarantee cyclic P d C) :
    DenseMachineGuarantee Dyadic cyclic P d C := by
  intro I _ e he m a l s legal reset hl ends p hp
  obtain ⟨g, start, read, rep⟩ := realize_grid_experiment (fun i => P (e i)) m legal
  have ends' (i : I) : (P (e i)).run g.policy [] = a i ∧ (a i).length = l ∧
      g.after (a i) = s ∧ g.tieFree (a i) := by
    obtain ⟨run, len, state⟩ := ends i
    have same := rep i
    rw [run] at same
    exact ⟨same.1, len, same.2.1.trans state, same.2.2⟩
  have h := risk I e he m.State g a l s (fun hc => (reset hc).trans start.symm) hl ends' p hp
  rw [read] at h
  exact h

theorem extract_grid_channel [Fintype Y] (cyclic : Bool) (hc : 0 ≤ C)
    (risk : GridGuarantee cyclic P d C) (first : cyclic = true → TrainsFirst P)
    (len : GridTrainBudget P T) (reads : DenseReadBudget Dyadic d T) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ ReadsOn Dyadic f T ∧ GlobalOn Dyadic M f C :=
  extract_dense_machine_channel Dyadic cyclic dense_dyadic hc (risk.machine) first len.machine reads

end Langford
end

/- Part 17: Marginal -/

/-!
The alternative interpretation uses a single unconditional target mean.
A constant oracle table then attains zero regret. For three retained labels
that scalar cannot distinguish all strictly positive probability laws.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y I : Type}

namespace Record

noncomputable def targetSum : Record X → ℝ
  | [] => 0
  | (_, a) :: h => (a : ℝ) + targetSum h

noncomputable def targetMean (h : Record X) : ℝ := targetSum h / h.length

theorem targetMean_bounds (h : Record X) : 0 ≤ targetMean h ∧ targetMean h ≤ 1 := by
  have hs : 0 ≤ targetSum h ∧ targetSum h ≤ (h.length : ℝ) := by
    induction h with
    | nil => simp [targetSum]
    | cons r h ih =>
      obtain ⟨x,a⟩ := r
      simp only [targetSum, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨add_nonneg a.property.1 ih.1,
        (add_le_add a.property.2 ih.2).trans_eq (add_comm _ _)⟩
  refine ⟨div_nonneg hs.1 (Nat.cast_nonneg _), ?_⟩
  rcases (Nat.cast_nonneg (α := ℝ) h.length).eq_or_lt with he | hl
  · simp [targetMean, ← he]
  · exact (div_le_iff₀ hl).mpr (by simpa using hs.2)

noncomputable def scalarPolicy : Policy (X × UnitVal) X := fun h _ =>
  ⟨targetMean h, targetMean_bounds h⟩

variable [Fintype I]

noncomputable def scalarMean (a : I → Record X) (p : I → ℝ) : ℝ := ∑ i, p i * targetMean (a i)

theorem scalarMean_bounds (a : I → Record X) {p : I → ℝ} (hp : Interior p) :
    0 ≤ scalarMean a p ∧ scalarMean a p ≤ 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hp.1 i).le (targetMean_bounds (a i)).1
  · exact (sum_le_sum (s := univ) fun i _ =>
      mul_le_of_le_one_right (hp.1 i).le (targetMean_bounds (a i)).2).trans_eq hp.2

noncomputable def scalarRisk [DecidableEq X] (a : I → Record X) (p : I → ℝ) (b : Table X) : ℝ :=
  ∑ x ∈ unionRows a, mass a p x * ((b x : ℝ) - scalarMean a p)^2

end Record

variable [DecidableEq X]

/-- The common-endpoint guarantee with the same unconditional mean at every feature. -/
noncomputable def ScalarGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.scalarRisk a p b

variable {P : Y → Training X} {d : Y → Decoder X} {C : ℝ} {T : ℕ}

namespace ScalarGuarantee

private theorem exact_at (risk : ScalarGuarantee P d C) [Fintype I]
    (e : I → Y) (he : Function.Injective e) (o : Policy (X × UnitVal) X)
    (a : I → Record X) (l : ℕ) (b : Table X) (hl : 0 < l)
    (same : ∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b)
    (p : I → ℝ) (hp : Interior p) (hb : ∀ x, (b x : ℝ) = Record.scalarMean a p) (j : I) :
    ((d (e j)).eval b : ℝ) = p j := by
  have bound := risk I e he o a l b hl same p hp
  have zero : Record.scalarRisk a p b = 0 := by
    simp [Record.scalarRisk, hb]
  rw [zero, mul_zero] at bound
  have small : p j * (((d (e j)).eval b : ℝ) - p j)^2 ≤ 0 :=
    (single_le_sum (f := fun i => p i * (((d (e i)).eval b : ℝ) - p i)^2)
      (fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)) (mem_univ j)).trans bound
  by_contra ne
  exact (not_lt_of_ge small) (mul_pos (hp.1 j) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))

private theorem empirical_injective (risk : ScalarGuarantee P d C)
    (pos : ∀ y, 0 < ((P y).run Record.scalarPolicy []).length) :
    Function.Injective (fun y => (P y).run Record.scalarPolicy []) := by
  intro y z eq
  by_contra ne
  let h := (P y).run Record.scalarPolicy []
  have point : ((d y).eval (Record.scalarPolicy h) : ℝ) = 1 :=
    risk.exact_at (fun _ : Unit => y) (fun _ _ _ => Subsingleton.elim _ _) Record.scalarPolicy
      (fun _ => h) h.length (Record.scalarPolicy h) (pos y) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩
      (fun _ => by simp [Record.scalarPolicy, Record.scalarMean]) ()
  let e : Bool → Y := fun i => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, (P (e i)).run Record.scalarPolicy [] = h := by
    intro i
    cases i
    · exact eq.symm
    · rfl
  have fair : ((d y).eval (Record.scalarPolicy h) : ℝ) = 1 / 2 :=
    risk.exact_at e inj Record.scalarPolicy (fun _ => h) h.length (Record.scalarPolicy h)
      (pos y) (fun i => ⟨same i, rfl, rfl⟩) (fun _ => 1/2)
      ⟨fun _ => by norm_num, by norm_num⟩
      (fun _ => by simp [Record.scalarPolicy, Record.scalarMean]) true
  rw [point] at fair
  norm_num at fair

end ScalarGuarantee

private theorem sum_three (v : Fin 3 → ℝ) : ∑ i, v i = v 0 + v 1 + v 2 := by
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hu]
  simp [add_assoc]

/- The cyclic perturbation preserves both total probability and target mean.
If it vanishes, all coefficients coincide and a fixed perturbation works. -/
theorem scalar_collision (z : Fin 3 → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (inj : ∀ p q : Fin 3 → ℝ, Interior p → Interior q →
      (∑ i, p i * z i) = (∑ i, q i * z i) → p = q) : False := by
  let p : Fin 3 → ℝ := fun _ => 1/3
  let q : Fin 3 → ℝ := fun i =>
    if i = 0 then 1/3 + (z 1 - z 2)/6
    else if i = 1 then 1/3 + (z 2 - z 0)/6
    else 1/3 + (z 0 - z 1)/6
  have h₂₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₂₁ : (2 : Fin 3) ≠ 1 := by decide
  have hp : Interior p := ⟨fun _ => by norm_num [p], by rw [sum_three]; norm_num [p]⟩
  have hq : Interior q := by
    constructor
    · intro i
      have pos (j k : Fin 3) : 0 < 1/3 + (z j - z k)/6 := by
        linarith only [(hz j).1, (hz k).2]
      unfold q
      split
      · exact pos _ _
      · split <;> exact pos _ _
    · rw [sum_three]
      norm_num [q, h₂₀, h₂₁]
      ring
  have eq := inj p q hp hq (by rw [sum_three, sum_three]; norm_num [p, q, h₂₀, h₂₁]; ring)
  have h₀ := congrFun eq 0
  have h₂ := congrFun eq 2
  norm_num [p, q, h₂₀, h₂₁] at h₀ h₂
  have e₁ : z 1 = z 2 := by linarith only [h₀]
  have e₀ : z 0 = z 1 := by linarith only [h₂]
  let r : Fin 3 → ℝ := fun i => if i = 0 then 1/2 else 1/4
  have hr : Interior r := by
    constructor
    · intro i
      unfold r
      split <;> norm_num
    · rw [sum_three]
      norm_num [r, h₂₀]
  have bad := congrFun (inj p r hp hr
    (by rw [sum_three, sum_three, e₀, e₁]; norm_num [p, r, h₂₀]; ring)) 0
  norm_num [p, r] at bad

/-- The scalar guarantee fails even with unrestricted decoder reads. -/
theorem scalar_impossible [Fintype Y] (hbig : 2 * T^2 < Fintype.card Y)
    (len : ∀ y o, 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T) :
    ¬ ScalarGuarantee P d C := by
  intro risk
  obtain ⟨s, g, l, size, hl, realize⟩ :=
    select_paths (fun y o => (P y).run o []) len (Train.causal P) Record.scalarPolicy
      (risk.empirical_injective (fun y => (len y _).1))
  have h3 : Fintype.card (Fin 3) ≤ s.card := by
    rw [Fintype.card_fin]
    by_contra h
    have hs : s.card ≤ 2 := by omega
    rw [mul_comm] at hbig
    exact (not_le.mpr hbig) (size.trans (Nat.mul_le_mul_left _ hs))
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset h3
  have mem (i : Fin 3) : e i ∈ s := he ⟨i,rfl⟩
  let a : Fin 3 → Record X := fun i => g (e i)
  apply scalar_collision (fun i => Record.targetMean (a i)) (fun _ => Record.targetMean_bounds _)
  intro p q hp hq eq
  let b : Table X := fun _ => ⟨Record.scalarMean a p, Record.scalarMean_bounds a hp⟩
  obtain ⟨o, ho⟩ := realize b
  have same (i : Fin 3) : (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b :=
    ⟨(ho _ (mem i)).1, hl _ (mem i), (ho _ (mem i)).2⟩
  have pos : 0 < l := by
    rw [← (same 0).2.1, ← (same 0).1]
    exact (len _ _).1
  funext i
  exact (risk.exact_at e e.injective o a l b pos same p hp (fun _ => rfl) i).symm.trans
    (risk.exact_at e e.injective o a l b pos same q hq (fun _ => eq) i)

/-- The same scalar comparison tested only on finite lookup policies and tables. -/
noncomputable def FiniteScalarGuarantee (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      FinitePolicy o → FiniteTable b →
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.scalarRisk a p b

theorem FiniteScalarGuarantee.guarantee (risk : FiniteScalarGuarantee P d C) :
    ScalarGuarantee P d C := by
  intro I _ e he o a l b hl endpoints p hp
  obtain ⟨o', b', ho', hb', ends, eval_eq, rows_eq⟩ :=
    replay_finite_experiment d e o a l b endpoints
  have loss_eq : Record.scalarRisk a p b' = Record.scalarRisk a p b := by
    apply sum_congr rfl
    intro x hx
    rw [rows_eq x hx]
  have h := risk I e he o' a l b' ho' hb' hl ends p hp
  simpa only [eval_eq, loss_eq] using h

theorem finite_scalar_impossible [Fintype Y] (hbig : 2 * T^2 < Fintype.card Y)
    (len : FiniteTrainBudget P T) : ¬ FiniteScalarGuarantee P d C :=
  fun risk => scalar_impossible hbig len.all risk.guarantee

end Langford
end

/- Part 18: DenseMask -/

/-!
Masking with restricted replies. A finite perturbation fixes a positive
error tolerance. The two rounded tables agree exactly on the actual menu,
even if every decision depends discontinuously on the replies.
-/
noncomputable section
open Finset
namespace Langford

private theorem dense_tolerance {v C : ℝ} (hv : 0 < v) (hc : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ 20 * C * ε^2 ≤ v := by
  let ε := v / (20 * C + v)
  have hd : 0 < 20 * C + v := by positivity
  have he : 0 < ε := div_pos hv hd
  have h1 : ε ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left (by positivity))
  refine ⟨ε, he, ?_⟩
  calc
    20 * C * ε^2 ≤ 20 * C * ε := mul_le_mul_of_nonneg_left
      (by rw [pow_two]; exact mul_le_of_le_one_right he.le h1) (by positivity)
    _ ≤ (20 * C + v) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv.le) he.le
    _ = v := mul_div_cancel₀ _ hd.ne'

private theorem dense_compare {a p q z t C ε s : ℝ} (hp : 0 < p) (ht : 0 < t)
    (he : q = p + t * z) (hmin : (1 - 1/2) * p ≤ q)
    (hε : 20 * C * ε^2 ≤ p * z^2 * t^2)
    (h₀ : p * (a - p)^2 ≤ C * ε^2)
    (h₁ : q * (a - q)^2 ≤ C * (2 * ε^2 + 4 * t^2 * s)) :
    p * z^2 ≤ 32 * C * s := by
  have gap : (q - p)^2 ≤ 2 * (a - p)^2 + 2 * (a - q)^2 := by
    linarith only [sq_nonneg (2*a - p - q)]
  have id : p * z^2 * t^2 = p * (q - p)^2 := by rw [he]; ring
  have key : p * z^2 * t^2 ≤ 2 * (p * (a - p)^2) + 4 * (q * (a - q)^2) := by
    linarith only [id, mul_le_mul_of_nonneg_left gap hp.le,
      mul_le_mul_of_nonneg_right hmin (sq_nonneg (a - q))]
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  linarith only [key, h₀, h₁, hε]

variable {Y X : Type} [Fintype Y] [Fintype X]

private theorem dense_mass (M : Channel Y X) {p : Y → ℝ} (hp : Interior p) :
    ∑ x, M.mass p x = 1 := by
  unfold Channel.mass
  rw [sum_comm]
  simp only [← sum_mul, M.col, one_mul, hp.2]

private theorem dense_target (M : Channel Y X) {D : UnitVal → Prop} {C : ℝ}
    {f : Y → Table X → ℝ} (hg : GlobalOn D M f C)
    (p : Y → ℝ) (hp : Interior p) (u : Y) (b : Table X) (hb : ∀ x, D (b x)) :
    p u * (f u b - p u)^2 ≤ C * ∑ x, M.mass p x * ((b x : ℝ) - M.mean p x)^2 := by
  refine le_trans ?_ (hg p hp b hb)
  exact single_le_sum (f := fun y => p y * (f y b - p y)^2)
    (fun y _ => mul_nonneg (hp.1 y).le (sq_nonneg _)) (mem_univ u)

private theorem dense_cost [DecidableEq X] (M : Channel Y X)
    (p q z : Y → ℝ) (t ε : ℝ) (hp : Interior p) (hq : Interior q)
    (he : ∀ y, q y = p y + t * z y) (hmin : ∀ y, (1 - 1/2) * p y ≤ q y)
    (Q : Finset X) (b c : Table X)
    (hb : ∀ x, ((b x : ℝ) - M.mean p x)^2 ≤ ε^2)
    (hc : ∀ x, ((c x : ℝ) - M.mean q x)^2 ≤ ε^2) :
    (∑ x, M.mass q x * (((if x ∈ Q then b x else c x : UnitVal) : ℝ) - M.mean q x)^2) ≤
      2 * ε^2 + 4 * t^2 * ∑ x ∈ Q, M.score p z x := by
  calc
    _ ≤ ∑ x, (M.mass q x * (2 * ε^2) + if x ∈ Q then 4 * t^2 * M.score p z x else 0) := by
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ Q
      · rw [if_pos hx, if_pos hx]
        have gap : ((b x : ℝ) - M.mean q x)^2 ≤
            2 * ε^2 + 2 * (M.mean p x - M.mean q x)^2 := by
          linarith only [hb x, sq_nonneg ((b x : ℝ) - 2 * M.mean p x + M.mean q x)]
        linarith only [row_bound M p q z t (1/2) hp hq he hmin x,
          mul_le_mul_of_nonneg_left gap (M.mass_pos hq x).le]
      · rw [if_neg hx, if_neg hx, add_zero]
        exact mul_le_mul_of_nonneg_left ((hc x).trans (by linarith only [sq_nonneg ε]))
          (M.mass_pos hq x).le
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, dense_mass M hq, one_mul, ← sum_filter, ← mul_sum]
      simp

/-- Only a one-coordinate risk estimate near the chosen law is needed. -/
theorem dense_local (M : Channel Y X) (D : UnitVal → Prop) (dense : DenseReplies D)
    {C : ℝ} {T : ℕ} (hc : 0 ≤ C) (f : Y → Table X → ℝ) (hq : ReadsOn D f T)
    (p : Y → ℝ) (hp : Interior p) (u : Y)
    (near : ∀ q : Y → ℝ, Interior q → (1 - 1/8) * p u ≤ q u →
      ∀ b : Table X, (∀ x, D (b x)) →
        q u * (f u b - q u)^2 ≤ C * ∑ x, M.mass q x * ((b x : ℝ) - M.mean q x)^2) :
    ∀ z : Y → ℝ, ∑ y, z y = 0 →
      ∃ Q : Finset X, Q.card ≤ T ∧ p u * (z u)^2 ≤ 32 * C * ∑ x ∈ Q, M.score p z x := by
  classical
  intro z hz
  by_cases hu : z u = 0
  · exact ⟨∅, by simp, by simp [hu]⟩
  obtain ⟨t, q, ht, hq', he, close⟩ := perturb p z hp hz
    (show (0:ℝ) < 1/8 by norm_num) (by norm_num)
  have hmin (y : Y) : (1 - 1/2) * p y ≤ q y := by
    linarith only [close y, hp.1 y]
  obtain ⟨ε, hε, htol⟩ := dense_tolerance
    (mul_pos (mul_pos (hp.1 u) (sq_pos_of_ne_zero hu)) (pow_pos ht 2)) hc
  obtain ⟨r, hr, _, err⟩ := dense.2 ε hε
  let B (v : Y → ℝ) (hv : Interior v) : Table X := fun x => r (M.bayes v hv x)
  have approx (v : Y → ℝ) (hv : Interior v) (x : X) :
      ((B v hv x : ℝ) - M.mean v x)^2 ≤ ε^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (err (M.bayes v hv x)) 2
  have hb (x : X) : D (B p hp x) := hr _
  obtain ⟨Q, size, replay⟩ := hq u (B p hp) hb
  refine ⟨Q, size, dense_compare (a := f u (B p hp)) (hp.1 u) ht (he u) (hmin u) htol ?_ ?_⟩
  · apply (near p hp (by linarith only [hp.1 u]) (B p hp) hb).trans
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ ∑ x, M.mass p x * ε^2 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (approx p hp x) (M.mass_pos hp x).le
      _ = _ := by rw [← sum_mul, dense_mass M hp, one_mul]
  · let b : Table X := fun x => if x ∈ Q then B p hp x else B q hq' x
    have hD (x : X) : D (b x) := by
      unfold b
      split <;> exact hr _
    have bound := near q hq' (close u) b hD
    rw [replay b hD (fun _ hx => if_pos hx)] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (dense_cost M p q z t ε hp hq' he hmin Q (B p hp) (B q hq')
        (approx p hp) (approx q hq')) hc)

/-- Exact Fisher comparison up to a universal constant. No continuity of the
decoder or of its choice of queried features is required. -/
theorem dense_masking (M : Channel Y X) (D : UnitVal → Prop) (dense : DenseReplies D)
    {C : ℝ} {T : ℕ} (hc : 0 ≤ C) (f : Y → Table X → ℝ) (hq : ReadsOn D f T)
    (hg : GlobalOn D M f C) : Fisher M (32*C) T := by
  intro p hp u
  exact dense_local M D dense hc f hq p hp u
    (fun q hq' _ => dense_target M hg q hq' u)

end Langford
end

/- Part 19: Elimination -/

noncomputable section
open Finset
namespace Langford

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/- Construct the span projector incrementally. The full row Gram identity
   packages both symmetry and idempotence. It is stronger than its diagonal
   used in the public lemma. -/
private theorem eliminateGram (e : Y → ℝ) (he : ∀ y, e y = 0 ∨ e y = 1)
    (vs : List (Y → ℝ)) :
    ∃ P : Y → Y → ℝ,
      (∀ y u, e u * P y u = P y u) ∧
      (∀ y z, (∑ u, P y u * P z u) = P y z) ∧
      (∑ y, P y y) ≤ (vs.length : ℝ) ∧
      (∀ v ∈ vs, ∀ u, (∑ y, v y * P y u) = e u * v u) := by
  induction vs with
  | nil =>
    refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp
  | cons v vs ih =>
    obtain ⟨P, hs, hg, ht, hp⟩ := ih
    let r : Y → ℝ := fun u => e u * v u - ∑ y, v y * P y u
    have hr (u : Y) : e u * r u = r u := by
      have hi : e u * e u = e u := by
        rcases he u with h | h <;> simp [h]
      dsimp only [r]
      rw [mul_sub, ← mul_assoc, hi, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_left_comm, hs]
    have orth (y : Y) : (∑ u, P y u * r u) = 0 := by
      calc
        _ = (∑ u, v u * P y u) - ∑ u, ∑ z, v z * (P y u * P z u) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _
          dsimp only [r]
          rw [mul_sub, ← mul_assoc, mul_comm (P y u) (e u), hs,
              mul_comm (P y u) (v u), Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro z _
          exact mul_left_comm _ _ _
        _ = 0 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hg]
          exact sub_self _
    have dotP (w : Y → ℝ) : (∑ u, (∑ y, w y * P y u) * r u) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, orth, mul_zero]
    have dotE (w : Y → ℝ) :
        (∑ u, e u * w u * r u) = ∑ u, w u * r u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_assoc, mul_left_comm, hr]
    by_cases hz : ∀ u, r u = 0
    · refine ⟨P, hs, hg, ?_, ?_⟩
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        exact ht.trans (le_add_of_nonneg_right zero_le_one)
      · intro w hw u
        rcases List.mem_cons.mp hw with h | h
        · subst w
          exact (sub_eq_zero.mp (hz u)).symm
        · exact hp w h u
    let d : ℝ := ∑ u, (r u)^2
    have hd : d ≠ 0 := by
      intro h
      apply hz
      intro u
      have hl : (r u)^2 ≤ d := by
        unfold d
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
        exact le_add_of_nonneg_left (sum_nonneg fun i _ => sq_nonneg (r i))
      rw [h] at hl
      have heq := le_antisymm hl (sq_nonneg (r u))
      rw [pow_two] at heq
      exact mul_self_eq_zero.mp heq
    have dotV : (∑ u, v u * r u) = d := by
      calc
        _ = ∑ u, (e u * v u - (∑ y, v y * P y u)) * r u := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, dotE, dotP, sub_zero]
        _ = d := by simp only [d, pow_two, r]
    let P' : Y → Y → ℝ := fun y u => P y u + (r y / d) * r u
    have update (w : Y → ℝ) (u : Y) :
        (∑ y, w y * P' y u) = (∑ y, w y * P y u) + (r u/d)*(∑ y, w y * r y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [P']
      ring
    refine ⟨P', ?_, ?_, ?_, ?_⟩
    · intro y u
      dsimp only [P']
      rw [mul_add, hs, mul_left_comm (e u), hr]
    · intro y z
      calc
        _ = ∑ u, (P y u * P z u + (r z/d)*(P y u * r u) +
              (r y/d)*(P z u * r u) + ((r y/d)*(r z/d))*(r u)^2) := by
          apply Finset.sum_congr rfl
          intro u _
          dsimp only [P']
          ring
        _ = P' y z := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hg, orth, mul_zero, add_zero]
          change P y z + (r y / d * (r z / d)) * d = P y z + (r y / d) * r z
          rw [mul_assoc, div_mul_cancel₀ _ hd]
    · have inc : (∑ y, (r y/d)*r y) = 1 := by
        calc
          _ = (∑ y, (r y)^2)/d := by
            rw [div_eq_mul_inv (∑ y, (r y)^2) d, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro y _
            ring
          _ = 1 := div_self hd
      dsimp only [P']
      rw [Finset.sum_add_distrib, inc, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact add_le_add ht le_rfl
    · intro w hw u
      rw [update]
      rcases List.mem_cons.mp hw with h | h
      · subst w
        rw [dotV, div_mul_cancel₀ _ hd]
        dsimp only [r]
        rw [add_comm, sub_add_cancel]
      · have old : (∑ y, w y * r y) = 0 := by
          rw [← dotE]
          simp_rw [← hp w h]
          exact dotP w
        rw [old, mul_zero, add_zero, hp w h]

/-- A coordinate-supported projector fixing the masked list, with trace
bounded by the number of input vectors, including dependent or zero rows. -/
theorem eliminate (e : Y → ℝ) (he : ∀ y, e y = 0 ∨ e y = 1) (vs : List (Y → ℝ)) :
    ∃ P : Y → Y → ℝ, (∀ y, ∑ u, (P y u)^2 = P y y) ∧
      (∀ y, e y = 0 → P y y = 0) ∧ (∑ y, P y y) ≤ (vs.length : ℝ) ∧
      (∀ v ∈ vs, ∀ u, ∑ y, v y * P y u = e u * v u) := by
  obtain ⟨P, hs, hg, ht, hp⟩ := eliminateGram e he vs
  refine ⟨P, ?_, ?_, ht, hp⟩
  · intro y
    simpa only [pow_two] using hg y y
  · intro y hy
    have h := hs y y
    rw [hy, zero_mul] at h
    exact h.symm

end Langford
end

/- Part 20: Frame -/

/-!
Complementary projectors at the four-adic support scales. Only the identities
needed in the estimates are retained in the certificate.
-/
noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X] (M : Channel Y X) (b : X → ℕ) (L : ℕ)

noncomputable def mask (q : ℕ) (y : Y) : ℝ :=
  if (L:ℝ) * M.tail b q y ≤ 4 then 1 else 0

omit [Fintype Y] in
theorem mask_binary (q : ℕ) (y : Y) :
    M.mask b L q y = 0 ∨ M.mask b L q y = 1 := by
  unfold mask
  split <;> simp

structure Frame where
  P : ℕ → Y → Y → ℝ
  diag : ∀ q y, ∑ u, (P q y u)^2 = P q y y
  support : ∀ q y, M.mask b L q y = 0 → P q y y = 0
  trace : ∀ q, ∑ y, P q y y ≤ budget b q
  one : ∀ q u, ∑ y, P q y u = M.mask b L q u
  rows : ∀ q x, b x ≤ q → ∀ u,
    (∑ y, M.A x y * P q y u) = M.mask b L q u * M.A x u ∧
    (∑ y, M.B x y * P q y u) = M.mask b L q u * M.B x u

theorem build_frame : Nonempty (M.Frame b L) := by
  classical
  let vs (q : ℕ) := (fun _ : Y => (1:ℝ)) ::
    ((big b q).toList.map M.A ++ (big b q).toList.map M.B)
  choose P hd hs ht hv using
    fun q => eliminate (M.mask b L q) (M.mask_binary b L q) (vs q)
  refine ⟨⟨P, hd, hs, ?_, ?_, ?_⟩⟩
  · intro q
    apply (ht q).trans
    simp only [vs, List.length_cons, List.length_append, List.length_map, length_toList,
      Nat.cast_add, Nat.cast_one, budget]
    exact le_of_eq (by ring)
  · intro q u
    simpa using hv q (fun _ => 1) (by simp [vs]) u
  · intro q x h u
    have hx : x ∈ (big b q).toList := by simp [big, h]
    constructor
    · exact hv q (M.A x) (List.mem_cons.mpr (Or.inr (List.mem_append_left _
        (List.mem_map.mpr ⟨x, hx, rfl⟩)))) u
    · exact hv q (M.B x) (List.mem_cons.mpr (Or.inr (List.mem_append_right _
        (List.mem_map.mpr ⟨x, hx, rfl⟩)))) u

variable {M b L} (D : M.Frame b L)

theorem Frame.diag_nonneg (q : ℕ) (y : Y) : 0 ≤ D.P q y y := by
  rw [← D.diag]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem Frame.tail_bound (q : ℕ) (y : Y) :
    (L:ℝ) * M.tail b q y * D.P q y y ≤ 4 * D.P q y y := by
  by_cases h : (L:ℝ) * M.tail b q y ≤ 4
  · exact mul_le_mul_of_nonneg_right h (D.diag_nonneg q y)
  · rw [D.support q y (by simp [mask,h]), mul_zero, mul_zero]

variable [DecidableEq Y]

noncomputable def Frame.w (q : ℕ) (u y : Y) : ℝ :=
  (if y = u then M.mask b L q u else 0) - D.P q y u

noncomputable def Frame.z (u y : Y) : ℝ := ∑ q ∈ range L, D.w q u y

theorem Frame.tangent (u : Y) : ∑ y, D.z u y = 0 := by
  unfold Frame.z
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  simp [Frame.w, sum_sub_distrib, D.one]

theorem Frame.eval_w (p : Y → ℝ) (x : X) (u : Y) (q : ℕ) :
    (∑ y, M.g p x y * D.w q u y) =
      M.mask b L q u * M.g p x u - ∑ y, M.g p x y * D.P q y u := by
  simp [Frame.w, mul_sub, sum_sub_distrib, mul_ite, mul_comm]

theorem Frame.big_vanish (p : Y → ℝ) (x : X) (u : Y) (q : ℕ) (h : b x ≤ q) :
    (∑ y, M.g p x y * D.w q u y) = 0 := by
  obtain ⟨ha,hb⟩ := D.rows q x h u
  rw [D.eval_w]
  simp only [g, sub_mul, sum_sub_distrib, mul_assoc (M.mean p x), ← mul_sum, ha, hb]
  ring

end Langford.Channel
end

/- Part 21: Scales -/

noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X]

theorem geom_two (n : ℕ) : ∑ q ∈ range n, (2:ℝ)^q / 2^n ≤ 1 := by
  have h : (∑ q ∈ range n, (2:ℝ)^q) = 2^n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, h, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact sub_le_self _ zero_le_one

/- Retain the endpoint in the induction. The coefficient 3/2 will also
give the pointwise budget cap directly from the total budget. -/
private theorem geom_four (b L : ℕ) (hb : b ≤ L) :
    (∑ q ∈ range L, if b ≤ q then (1:ℝ) / 4^q else 0) ≤ (3/2) / 4^b := by
  suffices h : (∑ q ∈ range L, if b ≤ q then (1:ℝ) / 4^q else 0) +
      (3/2) / 4^L ≤ (3/2) / 4^b from
    (le_add_of_nonneg_right (by positivity)).trans h
  induction L with
  | zero =>
    have : b = 0 := Nat.eq_zero_of_le_zero hb
    simp [this]
  | succ L ih =>
    rcases hb.eq_or_lt with h | h
    · subst b
      have hz : (∑ q ∈ range (L+1), if L+1 ≤ q then (1:ℝ) / 4^q else 0) = 0 :=
        sum_eq_zero fun _ hq => if_neg (not_le.mpr (mem_range.mp hq))
      rw [hz, zero_add]
    · have hl : b ≤ L := Nat.le_of_lt_succ h
      have step : (1:ℝ) / 4^L + (3/2) / 4^(L+1) ≤ (3/2) / 4^L := by
        have heq : (3/2:ℝ) / (4^L * 4) = (3/8:ℝ) / 4^L := by ring
        rw [pow_succ, heq, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [sum_range_succ, if_pos hl, add_assoc]
      exact (add_le_add le_rfl step).trans (ih hl)

private theorem level (a n : ℝ) (ha : a ≤ n) (L : ℕ) :
    ∃ b : ℕ, b ≤ L ∧ a * 4^b ≤ n ∧ (b < L → n ≤ a * 4^(b+1)) := by
  induction L with
  | zero => exact ⟨0, le_rfl, by simpa using ha, fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ L ih =>
    by_cases h : a * 4^(L+1) ≤ n
    · exact ⟨L+1, le_rfl, h, fun h' => (Nat.lt_irrefl _ h').elim⟩
    obtain ⟨b, hb, hw, hmax⟩ := ih
    refine ⟨b, hb.trans (Nat.le_succ L), hw, fun _ => ?_⟩
    rcases hb.eq_or_lt with h' | h'
    · rw [h']
      exact le_of_not_ge h
    · exact hmax h'

private theorem sum_sizes (M : Channel Y X) {T : ℕ} (hdeg : Degree M T) :
    ∑ x, M.size x ≤ (Fintype.card Y : ℝ) * T := by
  have expand (x : X) : M.size x = ∑ y, if 0 < M.A x y then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [size, supp]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Y, (T:ℝ) := by
      apply sum_le_sum
      intro y _
      rw [← sum_filter]
      simpa using (Nat.cast_le (α := ℝ)).mpr (hdeg y)
    _ = _ := by simp

private theorem total_budget (M : Channel Y X) {T L : ℕ} (hT : 1 ≤ (T:ℝ))
    (hdeg : Degree M T) (hn : 0 < (Fintype.card Y : ℝ)) (b : X → ℕ)
    (hb : ∀ x, b x ≤ L)
    (hmax : ∀ x, b x < L → (Fintype.card Y : ℝ) ≤ M.size x * 4^(b x + 1)) :
    ∑ q ∈ range L, budget b q / (4:ℝ)^q ≤ 16 * (T:ℝ) := by
  have hrow (x : X) : (∑ q ∈ range L, if b x ≤ q then (1:ℝ) / 4^q else 0) ≤
      6 / (Fintype.card Y : ℝ) * M.size x := by
    by_cases h : b x < L
    · apply (geom_four (b x) L (hb x)).trans
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn]
      have hx := hmax x h
      rw [pow_succ] at hx
      linarith only [hx]
    · have hz : (∑ q ∈ range L, if b x ≤ q then (1:ℝ) / 4^q else 0) = 0 :=
        sum_eq_zero fun _ hq => if_neg (fun h' => h (lt_of_le_of_lt h' (mem_range.mp hq)))
      rw [hz]
      unfold size
      positivity
  have expand (q : ℕ) : budget b q / (4:ℝ)^q =
      1 / (4:ℝ)^q + 2 * ∑ x, if b x ≤ q then (1:ℝ) / 4^q else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    unfold budget big
    ring
  have hgeom : ∑ q ∈ range L, (1:ℝ) / 4^q ≤ 3/2 := by
    simpa using geom_four 0 L (Nat.zero_le _)
  simp_rw [expand]
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  calc
    _ ≤ 3/2 + 2 * ∑ x, 6 / (Fintype.card Y : ℝ) * M.size x :=
      add_le_add hgeom (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hrow x) (by norm_num))
    _ ≤ 3/2 + 2 * (6 / (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) * T)) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_sizes M hdeg) (by positivity)) (by norm_num))
    _ ≤ _ := by
      rw [← mul_assoc (6 / (Fintype.card Y : ℝ)), div_mul_cancel₀ _ hn.ne']
      linarith only [hT]

/-- Truncate each row level at L. The column degree controls the sum of
the supports, hence the sum of the weighted budgets at all scales. -/
theorem build_scales (M : Channel Y X) {T L : ℕ} (hT : 1 ≤ T) (hdeg : Degree M T)
    (hn : 16 * T * 4^L ≤ Fintype.card Y) : ∃ b : X → ℕ, M.Scales T L b := by
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hn' : 16 * (T:ℝ) * 4^L ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (Fintype.card Y : ℝ) := lt_of_lt_of_le (by positivity) hn'
  have hw (x : X) : M.size x ≤ (Fintype.card Y : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ (M.supp x))
  have hex := fun x => level _ _ (hw x) L
  choose b hb hwidth hmax using hex
  have ht := total_budget M hT' hdeg hpos b hb hmax
  refine ⟨b, hb, hwidth, ?_, ht.trans (by linarith only [hT'])⟩
  intro q hq
  have hs : budget b q / (4:ℝ)^q ≤ 16 * (T:ℝ) :=
    (single_le_sum (f := fun j => budget b j / (4:ℝ)^j)
      (fun _ _ => by unfold budget; positivity) hq).trans ht
  have hq' : (4:ℝ)^q * 4 ≤ (4:ℝ)^L := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hq)
  have hbq := (div_le_iff₀ (by positivity)).mp hs
  linarith only [hbq, mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) T), hn']

end Langford.Channel
end

/- Part 22: Trace -/

/-! The sum of complementary projections has large trace, even if some
individual masks are empty. -/
noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X]
variable {M : Channel Y X} {b : X → ℕ} {L T : ℕ}

theorem prefix_sum (n L : ℕ) (hn : n ≤ L) (f : ℕ → ℝ) :
    (∑ q ∈ range L, if q < n then f q else 0) = ∑ q ∈ range n, f q := by
  rw [← sum_filter]
  have heq : (range L).filter (fun q => q < n) = range n := by
    ext q
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le hn
  rw [heq]

omit [Fintype Y] in
theorem tail_nonneg (M : Channel Y X) (b : X → ℕ) (q : ℕ) (y : Y) :
    0 ≤ M.tail b q y := by
  apply sum_nonneg
  intro x _
  split
  · exact mul_nonneg (by positivity) ((M.nonneg x y).trans (M.le x y))
  · exact le_rfl

theorem Scales.tail_total (S : M.Scales T L b) (y : Y) :
    (∑ q ∈ range L, M.tail b q y) ≤ 1 := by
  unfold tail
  rw [sum_comm]
  calc
    _ ≤ ∑ x, M.A x y := by
      apply sum_le_sum
      intro x _
      rw [prefix_sum _ _ (S.small x), ← sum_mul]
      exact mul_le_of_le_one_left (M.A_nonneg x y) (geom_two (b x))
    _ = 1 := M.col y

theorem Scales.mask_total (S : M.Scales T L b) (y : Y) :
    3 * (L:ℝ) / 4 ≤ ∑ q ∈ range L, M.mask b L q y := by
  have hm (q : ℕ) : 1 - (L:ℝ) * M.tail b q y / 4 ≤ M.mask b L q y := by
    unfold mask
    split
    · exact sub_le_self _ (div_nonneg (mul_nonneg (by positivity) (M.tail_nonneg b q y))
        (by norm_num))
    · linarith
  refine le_trans ?_ (sum_le_sum (fun q _ => hm q))
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    div_eq_mul_inv, ← sum_mul, ← mul_sum]
  have h := mul_le_mul_of_nonneg_left (S.tail_total y) (Nat.cast_nonneg (α := ℝ) L)
  linarith

variable (D : M.Frame b L)

theorem Frame.trace_lower [DecidableEq Y] (S : M.Scales T L b) :
    (Fintype.card Y : ℝ) * L / 2 ≤ ∑ u, D.z u u := by
  have he : ∑ _ : Y, 3 * (L:ℝ) / 4 ≤ ∑ y, ∑ q ∈ range L, M.mask b L q y :=
    sum_le_sum (fun y _ => S.mask_total y)
  have ht : (∑ q ∈ range L, ∑ y, D.P q y y) ≤
      ∑ _ ∈ range L, (Fintype.card Y : ℝ) / 4 :=
    sum_le_sum (fun q hq => (D.trace q).trans (S.cap q hq))
  simp only [sum_const, card_univ, card_range, nsmul_eq_mul] at he ht
  rw [sum_comm] at ht
  simp only [Frame.z, Frame.w, if_true, sum_sub_distrib]
  linarith

theorem Frame.square_lower [DecidableEq Y] (S : M.Scales T L b) :
    (Fintype.card Y : ℝ) * (L:ℝ)^2 / 4 ≤ ∑ u, (D.z u u)^2 := by
  have h : (∑ u, ((L:ℝ) * D.z u u - (L:ℝ)^2 / 4)) ≤ ∑ u, (D.z u u)^2 := by
    apply sum_le_sum
    intro u _
    linarith [sq_nonneg (D.z u u - (L:ℝ)/2)]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  have a := mul_le_mul_of_nonneg_left (D.trace_lower S) (Nat.cast_nonneg (α := ℝ) L)
  linarith

end Langford.Channel
end

/- Part 23: Credit -/

/-! The correction terms in the complementary projection, and the
probability allocation used to control their cost. -/
noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X]
variable {M : Channel Y X} {b : X → ℕ} {L : ℕ}

namespace Frame
variable (D : M.Frame b L)

noncomputable def R (x : X) (u : Y) : ℝ :=
  ∑ q ∈ range (b x), (2:ℝ)^(b x) / 2^q * ∑ y, M.A x y * (D.P q y u)^2

noncomputable def F (p : Y → ℝ) (x : X) (u : Y) : ℝ :=
  ∑ q ∈ range (b x), ∑ y, M.g p x y * D.P q y u

noncomputable def N (M : Channel Y X) (b : X → ℕ) (L : ℕ) (x : X) (u : Y) : ℝ :=
  ∑ q ∈ range (b x), M.mask b L q u

noncomputable def total (u : Y) : ℝ := 1 / (L:ℝ) + ∑ x, M.size x * D.R x u

noncomputable def prob (u y : Y) : ℝ :=
  (1 / ((Fintype.card Y : ℝ) * L) +
    ∑ x, if 0 < M.A x y then D.R x u else 0) / D.total u

theorem R_nonneg (x : X) (u : Y) : 0 ≤ D.R x u := by
  apply sum_nonneg
  intro q _
  exact mul_nonneg (by positivity) (sum_nonneg
    (fun y _ => mul_nonneg (M.A_nonneg x y) (sq_nonneg _)))

end Frame
end Langford.Channel
end

/- Part 24: Accounting -/

/-!
At each scale a row contributes an amount bounded by the product of
its probability weight and a masked diagonal entry. The total budget
over every row and target follows by summing these finite identities.
-/
noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X]
variable {M : Channel Y X} {b : X → ℕ} {L T : ℕ}

theorem Scales.coef (S : M.Scales T L b) (x : X) (q : ℕ) :
    M.size x * ((2:ℝ)^(b x) / 2^q) ≤
      (Fintype.card Y : ℝ) / 4^q * (2^q / 2^(b x)) := by
  have he (n : ℕ) : (4:ℝ)^n = (2^n)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hx := S.width x
  rw [he] at hx ⊢
  have h1 : (0:ℝ) < 2^q := by positivity
  have h2 : (0:ℝ) < 2^(b x) := by positivity
  calc
    _ = M.size x * (2^(b x))^2 / (2^q * 2^(b x)) := by field_simp; ring
    _ ≤ (Fintype.card Y : ℝ) / (2^q * 2^(b x)) :=
      div_le_div_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp; ring

namespace Frame
variable (D : M.Frame b L)

/-- Summation over targets uses the squared row norm of P. -/
theorem sum_credit (x : X) :
    (∑ u, M.size x * D.R x u) =
      ∑ q ∈ range (b x), M.size x * ((2:ℝ)^(b x) / 2^q) *
        ∑ y, M.A x y * D.P q y y := by
  unfold R
  rw [← mul_sum, sum_comm, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum, sum_comm, mul_assoc]
  simp_rw [← mul_sum, D.diag]

theorem row_charge (S : M.Scales T L b) (x : X) :
    (∑ u, M.size x * D.R x u) ≤
      ∑ q ∈ range L, (Fintype.card Y : ℝ) / 4^q *
        ∑ y, (if q < b x then (2:ℝ)^q / 2^(b x) * M.A x y else 0) * D.P q y y := by
  rw [D.sum_credit, ← prefix_sum _ _ (S.small x)]
  apply sum_le_sum
  intro q _
  by_cases h : q < b x
  · simp only [if_pos h, mul_assoc, ← mul_sum]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.coef x q)
      (sum_nonneg fun y _ => mul_nonneg (M.A_nonneg x y) (D.diag_nonneg q y))
  · simp [h]

theorem all_charge (S : M.Scales T L b) :
    (∑ u, ∑ x, M.size x * D.R x u) ≤
      ∑ q ∈ range L, (Fintype.card Y : ℝ) / 4^q *
        ∑ y, M.tail b q y * D.P q y y := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun x _ => D.row_charge S x)) ?_
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul, tail]

/-- A tail on the mask costs at most four units per diagonal entry
after multiplying by the number of scales. -/
theorem scale_charge (q : ℕ) :
    (L:ℝ) * ((Fintype.card Y : ℝ) / 4^q *
        ∑ y, M.tail b q y * D.P q y y) ≤
      4 * (Fintype.card Y : ℝ) * (budget b q / 4^q) := by
  have h :
      (L:ℝ) * (∑ y, M.tail b q y * D.P q y y) ≤ 4 * budget b q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.trace q) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro y _
    rw [← mul_assoc]
    exact D.tail_bound q y
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by ring)

/-- A single bound on the total normalization suffices, without a
common menu or a uniform bound on any individual target. -/
theorem total_bound (S : M.Scales T L b) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    (L:ℝ) * (∑ u, D.total u) ≤ 73 * (Fintype.card Y : ℝ) * T := by
  have h0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have h1 := mul_le_mul_of_nonneg_left (D.all_charge S) h0.le
  rw [mul_sum (range L)] at h1
  have h2 := h1.trans (sum_le_sum fun q _ => D.scale_charge q)
  rw [← mul_sum] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left S.total (by positivity))
  simp only [Frame.total, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
  have hu : (L:ℝ) * ((Fintype.card Y:ℝ) * (1/(L:ℝ))) = Fintype.card Y := by
    field_simp
  rw [hu]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]

end Frame
end Langford.Channel
end

/- Part 25: Allocation -/

/-!
The distribution allocates each row's credit to every member of its support.
The additional uniform mass keeps all coordinates strictly positive.
-/

noncomputable section
open Finset
namespace Langford.Channel.Frame

variable {Y X : Type} [Fintype Y] [Fintype X]
variable {M : Channel Y X} {b : X → ℕ} {L : ℕ}

theorem total_pos (D : M.Frame b L) (hL : 1 ≤ L) (u : Y) : 0 < D.total u := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  apply add_pos_of_pos_of_nonneg (one_div_pos.mpr hl)
  exact sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (D.R_nonneg x u))

private theorem share_nonneg (D : M.Frame b L) (u y : Y) (x : X) :
    0 ≤ (if 0 < M.A x y then D.R x u else 0) := by
  split
  · exact D.R_nonneg x u
  · exact le_rfl

private theorem share_sum (D : M.Frame b L) (u : Y) (x : X) :
    (∑ y, if 0 < M.A x y then D.R x u else 0) = M.size x * D.R x u := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem prob_interior (D : M.Frame b L) (hL : 1 ≤ L) (u : Y) : Interior (D.prob u) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hn : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have ht := D.total_pos hL u
  constructor
  · intro y
    exact div_pos (add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos hn hl))
      (sum_nonneg (fun x _ => share_nonneg D u y x))) ht
  · have he : (Fintype.card Y : ℝ) * (1 / ((Fintype.card Y : ℝ) * L)) = 1 / (L : ℝ) := by
      field_simp
    apply mul_right_cancel₀ ht.ne'
    rw [sum_mul, one_mul]
    simp only [prob, div_mul_cancel₀ _ ht.ne', sum_add_distrib]
    rw [sum_const, nsmul_eq_mul, card_univ, he, sum_comm]
    simp only [share_sum, total]

theorem prob_row (D : M.Frame b L) (hL : 1 ≤ L) (u : Y) (x : X) (y : Y)
    (h : 0 < M.A x y) : D.R x u ≤ D.prob u y * D.total u := by
  rw [prob, div_mul_cancel₀ _ (D.total_pos hL u).ne']
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hx := single_le_sum (f := fun i => if 0 < M.A i y then D.R i u else 0)
    (fun i _ => share_nonneg D u y i) (mem_univ x)
  simpa only [if_pos h] using hx

theorem mix_interior [DecidableEq Y] (π : Y → ℝ) (hi : Interior π)
    (u : Y) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    Interior (fun y => (if y = u then 1-δ else 0) + δ * π y) := by
  constructor
  · intro y
    apply add_pos_of_nonneg_of_pos _ (mul_pos hd (hi.1 y))
    split
    · linarith only [hd']
    · exact le_rfl
  · simp [sum_add_distrib, ← mul_sum, hi.2]

end Langford.Channel.Frame
end

/- Part 26: Energy -/

/-!
Uniform energy estimate for an arbitrary finite menu. The first term of the
row decomposition is charged to the total mass of a probability law. The
second is charged at most once per chosen row, even for tiny row entries.
-/

noncomputable section
open Finset
namespace Langford.Channel

variable {Y X : Type} [Fintype Y] [Fintype X]

theorem g_abs_le (M : Channel Y X) {p : Y → ℝ} (hp : Interior p) (x : X) (y : Y) :
    |M.g p x y| ≤ M.A x y := by
  obtain ⟨h₀, h₁⟩ := M.mean_bounds hp x
  have hA := M.A_nonneg x y
  have hlo := mul_nonneg h₀ hA
  have hhi := mul_le_mul_of_nonneg_right h₁ hA
  rw [g, abs_le]
  constructor <;> linarith only [hlo, hhi, M.nonneg x y, M.le x y]

private theorem menu_mass (M : Channel Y X) {π : Y → ℝ} (hπ : Interior π)
    (Q : Finset X) : ∑ x ∈ Q, M.mass π x ≤ 1 := by
  calc
    _ ≤ ∑ x, M.mass π x := sum_le_sum_of_subset_of_nonneg (subset_univ Q)
      (fun x _ _ => (M.mass_pos hπ x).le)
    _ = 1 := by
      unfold mass
      rw [sum_comm]
      simp only [← sum_mul, M.col, one_mul, hπ.2]

private theorem weighted_contrast (M : Channel Y X) {p π : Y → ℝ}
    (hp : Interior p) (hπ : Interior π) (x : X) :
    |∑ y, M.g p x y * π y| ≤ M.mass π x := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro y _
  rw [abs_mul, abs_of_pos (hπ.1 y)]
  exact mul_le_mul_of_nonneg_right (M.g_abs_le hp x y) (hπ.1 y).le

-- A row may have zero credit. This proof divides only by δ and the row mass.
private theorem credit_energy (M : Channel Y X) {p π : Y → ℝ} {δ Λ : ℝ}
    (hp : Interior p) (hd : 0 < δ) (hl : 0 < Λ) (x : X)
    (hm : δ * M.mass π x ≤ M.mass p x) (r a : ℝ)
    (hr : ∀ y, 0 < M.A x y → r ≤ π y * Λ) (ha : a^2 ≤ (∑ y, M.A x y) * r) :
    a^2 / M.mass p x ≤ Λ / δ := by
  have hb : (∑ y, M.A x y) * r ≤ M.mass π x * Λ := by
    rw [mass, sum_mul, sum_mul]
    apply sum_le_sum
    intro y _
    rcases (M.A_nonneg x y).eq_or_lt with he | hy
    · simp [← he]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr y hy) hy.le
  apply (div_le_div_iff₀ (M.mass_pos hp x) hd).mpr
  calc
    _ ≤ M.mass π x * Λ * δ := mul_le_mul_of_nonneg_right (ha.trans hb) hd.le
    _ = Λ * (δ * M.mass π x) := by ring
    _ ≤ Λ * M.mass p x := mul_le_mul_of_nonneg_left hm hl.le

variable [DecidableEq Y]

private theorem mix_sum (u : Y) {p π : Y → ℝ} {δ : ℝ}
    (mix : ∀ y, p y = (if y = u then 1 - δ else 0) + δ * π y) (v : Y → ℝ) :
    ∑ y, v y * p y = (1 - δ) * v u + δ * ∑ y, v y * π y := by
  simp only [mix, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single u]
    · simp [mul_comm]
    · intro y _ hy
      simp [hy]
    · simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring

private theorem target_contrast (M : Channel Y X) (u : Y) {p π : Y → ℝ} {δ : ℝ}
    (hp : Interior p) (hπ : Interior π) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (mix : ∀ y, p y = (if y = u then 1 - δ else 0) + δ * π y) (x : X) :
    |M.g p x u| ≤ 2 * δ * M.mass π x := by
  have hc : ∑ y, M.g p x y * p y = 0 := by
    simp only [g, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    change (∑ y, M.B x y * p y) - M.mean p x * M.mass p x = 0
    rw [mean, div_mul_cancel₀ _ (M.mass_pos hp x).ne', sub_self]
  rw [mix_sum u mix (M.g p x)] at hc
  have hδ : 0 ≤ 1 - δ := by linarith only [hd']
  have h : (1 / 2 : ℝ) * |M.g p x u| ≤ δ * M.mass π x := by
    calc
      _ ≤ (1 - δ) * |M.g p x u| :=
        mul_le_mul_of_nonneg_right (by linarith only [hd']) (abs_nonneg _)
      _ = |(1 - δ) * M.g p x u| := by rw [abs_mul, abs_of_nonneg hδ]
      _ = δ * |∑ y, M.g p x y * π y| := by
        rw [eq_neg_of_add_eq_zero_left hc, abs_neg, abs_mul, abs_of_pos hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_contrast M hp hπ x) hd.le
  linarith only [h]

private theorem target_energy (M : Channel Y X) (u : Y) {p π : Y → ℝ} {δ : ℝ}
    (hp : Interior p) (hπ : Interior π) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (mix : ∀ y, p y = (if y = u then 1 - δ else 0) + δ * π y) (x : X)
    (hm : δ * M.mass π x ≤ M.mass p x) {n : ℝ} {L : ℕ} (hn : 0 ≤ n ∧ n ≤ (L : ℝ)) :
    (n * M.g p x u)^2 / M.mass p x ≤ 4 * (L : ℝ)^2 * δ * M.mass π x := by
  have hg := target_contrast M u hp hπ hd hd' mix x
  have hπx := M.mass_pos hπ x
  apply (div_le_iff₀ (M.mass_pos hp x)).mpr
  calc
    _ = (n * |M.g p x u|)^2 := by rw [mul_pow, mul_pow, sq_abs]
    _ ≤ ((L : ℝ) * (2 * δ * M.mass π x))^2 :=
      pow_le_pow_left₀ (mul_nonneg hn.1 (abs_nonneg _))
        (mul_le_mul hn.2 hg (abs_nonneg _) (Nat.cast_nonneg _)) 2
    _ = 4 * (L : ℝ)^2 * δ * M.mass π x * (δ * M.mass π x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- Energy control holds for every menu, independent of how it was chosen. -/
theorem menu_energy (M : Channel Y X) (u : Y) (p π z : Y → ℝ)
    (R N F : X → ℝ) (δ Λ : ℝ) {L T : ℕ}
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hl : 0 < Λ) (hp : Interior p) (hπ : Interior π)
    (mix : ∀ y, p y = (if y = u then 1-δ else 0) + δ * π y)
    (hπR : ∀ x y, 0 < M.A x y → R x ≤ π y * Λ)
    (hN : ∀ x, 0 ≤ N x ∧ N x ≤ (L : ℝ))
    (hF : ∀ x, (F x)^2 ≤ (∑ y, M.A x y) * R x)
    (hz : ∀ x, (∑ y, M.g p x y * z y) = N x * M.g p x u - F x)
    (Q : Finset X) (hQ : Q.card ≤ T) :
    ∑ x ∈ Q, M.score p z x ≤ 8 * (L : ℝ)^2 * δ + 2 * (T : ℝ) * Λ / δ := by
  have row (x : X) : M.score p z x ≤ 8 * (L : ℝ)^2 * δ * M.mass π x + 2 * Λ / δ := by
    have hm : δ * M.mass π x ≤ M.mass p x := by
      change δ * M.mass π x ≤ ∑ y, M.A x y * p y
      rw [mix_sum u mix (M.A x)]
      exact le_add_of_nonneg_left (mul_nonneg (by linarith only [hd']) (M.A_nonneg x u))
    have h₁ := target_energy M u hp hπ hd hd' mix x hm (hN x)
    have h₂ := credit_energy M hp hd hl x hm (R x) (F x) (hπR x) (hF x)
    have hs (a b : ℝ) : (a - b)^2 ≤ 2 * a^2 + 2 * b^2 := by
      linarith only [sq_nonneg (a + b)]
    rw [score, hz x]
    calc
      _ ≤ (2 * (N x * M.g p x u)^2 + 2 * (F x)^2) / M.mass p x :=
        div_le_div_of_nonneg_right (hs _ _) (M.mass_pos hp x).le
      _ = 2 * ((N x * M.g p x u)^2 / M.mass p x) +
            2 * ((F x)^2 / M.mass p x) := by ring
      _ ≤ 2 * (4 * (L : ℝ)^2 * δ * M.mass π x) + 2 * (Λ / δ) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ Q, (8 * (L : ℝ)^2 * δ * M.mass π x + 2 * Λ / δ) :=
      sum_le_sum (fun x _ => row x)
    _ = 8 * (L : ℝ)^2 * δ * (∑ x ∈ Q, M.mass π x) + (Q.card : ℝ) * (2 * Λ / δ) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 8 * (L : ℝ)^2 * δ * 1 + (T : ℝ) * (2 * Λ / δ) :=
      add_le_add (mul_le_mul_of_nonneg_left (menu_mass M hπ Q) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (by positivity))
    _ = _ := by ring

end Langford.Channel
end

/- Part 27: Residual -/

noncomputable section
open Finset
namespace Langford.Channel.Frame

/- The two nonnegative coefficients a ± g let us apply weighted
Young's inequality even at a = 0, without dividing by a. -/
private theorem weighted_young {a g t h : ℝ} (hg : |g| ≤ a) (ht : 0 < t)
    (hh : t * h = 1) (s r : ℝ) :
    2 * s * (g * r) ≤ t * (s^2 * a) + h * (a * r^2) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  have hp := mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (t*s + r))
  have hm := mul_nonneg (show 0 ≤ a + g by linarith only [h₁]) (sq_nonneg (t*s - r))
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc t h, hh, one_mul]
  linarith only [hp, hm]

private theorem quadratic_bound {a f r : ℝ} (ha : 0 < a)
    (h : ∀ s : ℝ, 2 * s * f ≤ s^2 * a + r) : f^2 ≤ a * r := by
  let s := f / a
  have he : f = s * a := (div_mul_cancel₀ _ ha.ne').symm
  have hs := h s
  rw [he] at hs ⊢
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

variable {Y X : Type} [Fintype Y] [Fintype X]
variable {M : Channel Y X} {b : X → ℕ} {L : ℕ}

/-- The weighted Cauchy estimate for a row and a target column.
The forward weights have sum at most one, and the reciprocal weights
are precisely those used to assign the row's credit. -/
theorem correction (D : M.Frame b L) {p : Y → ℝ} (hp : Interior p) (x : X) (u : Y) :
    (D.F p x u)^2 ≤ (∑ y, M.A x y) * D.R x u := by
  apply quadratic_bound
  · obtain ⟨y, hy⟩ := M.occupied x
    exact sum_pos' (fun i _ => M.A_nonneg x i) ⟨y, mem_univ _, hy⟩
  intro s
  have row (q : ℕ) :
      2 * s * (∑ y, M.g p x y * D.P q y u) ≤
        (2:ℝ)^q / 2^(b x) * (s^2 * ∑ y, M.A x y) +
        (2:ℝ)^(b x) / 2^q * ∑ y, M.A x y * (D.P q y u)^2 := by
    simp only [mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    apply weighted_young (M.g_abs_le hp x y) (by positivity)
    field_simp
  have hs := sum_le_sum (s := range (b x)) (fun q _ => row q)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  exact mul_le_of_le_one_left
    (mul_nonneg (sq_nonneg _) (sum_nonneg (fun y _ => M.A_nonneg x y))) (geom_two _)

end Langford.Channel.Frame
end

/- Part 28: Witness -/

/-! At each target the chosen law and tangent vector control all menus
of the permitted size. A different menu may be selected for every test. -/
noncomputable section
open Finset
namespace Langford

variable {Y X : Type} [Fintype Y] [Fintype X]

/-- Only laws concentrating at least seven eighths on the requested label
are needed, and the menu can depend on the direction. -/
noncomputable def Focused (M : Channel Y X) (C : ℝ) (T : ℕ) : Prop :=
  ∀ p : Y → ℝ, Interior p → ∀ u : Y, (7/8 : ℝ) ≤ p u →
    ∀ z : Y → ℝ, ∑ y, z y = 0 →
      ∃ Q : Finset X, Q.card ≤ T ∧ 1/2 * (z u)^2 ≤ C * ∑ x ∈ Q, M.score p z x

theorem Fisher.focused {M : Channel Y X} {C : ℝ} {T : ℕ} (hf : Fisher M C T) :
    Focused M C T := by
  intro p hp u hu z hz
  obtain ⟨Q, hQ, h⟩ := hf p hp u z hz
  have half : 1/2 ≤ p u := by linarith only [hu]
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right half (sq_nonneg _)).trans h⟩

namespace Channel.Frame

variable {M : Channel Y X} {b : X → ℕ} {L T : ℕ} {C : ℝ}
variable (D : M.Frame b L)

theorem N_bounds (S : M.Scales T L b) (x : X) (u : Y) :
    0 ≤ N M b L x u ∧ N M b L x u ≤ (L:ℝ) := by
  constructor
  · apply sum_nonneg
    intro q _
    rcases M.mask_binary b L q u with h | h <;> simp [h]
  · calc
      _ ≤ ∑ _ ∈ range (b x), (1:ℝ) := by
        apply sum_le_sum
        intro q _
        rcases M.mask_binary b L q u with h | h <;> simp [h]
      _ = (b x:ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (S.small x)

variable [DecidableEq Y]

theorem decompose (S : M.Scales T L b) (p : Y → ℝ) (x : X) (u : Y) :
    (∑ y, M.g p x y * D.z u y) = N M b L x u * M.g p x u - D.F p x u := by
  simp only [z, mul_sum]
  rw [sum_comm, N, F, sum_mul, ← sum_sub_distrib, ← prefix_sum _ _ (S.small x)]
  apply sum_congr rfl
  intro q _
  by_cases h : q < b x
  · rw [if_pos h, D.eval_w]
  · rw [if_neg h, D.big_vanish p x u q (not_lt.mp h)]

theorem target_bound (S : M.Scales T L b) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hf : Focused M C T) (u : Y) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (D.z u u)^2 / 2 ≤ (1+C) * (8 * (L:ℝ)^2 * δ + 2 * (T:ℝ) * D.total u / δ) := by
  let p := fun y => (if y = u then 1-δ else 0) + δ * D.prob u y
  have hπ := D.prob_interior hL u
  have half : δ ≤ 1/2 := by linarith only [hd']
  have hp : Interior p := mix_interior _ hπ u δ hd half
  have hu : 7/8 ≤ p u := by
    simp only [p, if_true]
    linarith only [hd', mul_pos hd (hπ.1 u)]
  obtain ⟨Q,hQ,h⟩ := hf p hp u hu (D.z u) (D.tangent u)
  have hq := M.menu_energy u p (D.prob u) (D.z u) (fun x => D.R x u)
    (fun x => N M b L x u) (fun x => D.F p x u) δ (D.total u)
    hd half (D.total_pos hL u) hp hπ (fun _ => rfl)
    (D.prob_row hL u) (fun x => N_bounds S x u) (fun x => D.correction hp x u)
    (fun x => D.decompose S p x u) Q hQ
  calc
    _ = 1/2 * (D.z u u)^2 := by ring
    _ ≤ C * ∑ x ∈ Q, M.score p (D.z u) x := h
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) hq
        (sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (M.mass_pos hp x).le) (by positivity)

end Channel.Frame
end Langford
end

/- Part 29: MatrixBound -/

/-!
A lower bound for the stochastic matrix problem. There is no floor on A,
no restriction on ratios B/A beyond [0,1], and no regularity hypothesis.
-/
noncomputable section
open Finset
namespace Langford

variable {Y X : Type} [Fintype Y] [Fintype X] {L T : ℕ} {C : ℝ}

namespace Channel.Frame
variable {M : Channel Y X} {b : X → ℕ} (D : M.Frame b L)

private theorem substitute (C l t a : ℝ) (hC : 0 ≤ C) :
    (1+C) * (8 * l^2 * (1 / (128 * (1+C))) + 2 * t * a / (1 / (128 * (1+C)))) =
      l^2 / 16 + 256 * (1+C)^2 * t * a := by
  have hp : 0 < 1+C := by positivity
  field_simp
  ring

theorem sum_bound (S : M.Scales T L b) (hL : 1 ≤ L) (hC : 0 ≤ C) (hf : Focused M C T) :
    (Fintype.card Y : ℝ) * (L:ℝ)^2 / 16 ≤ 256 * (1+C)^2 * (T:ℝ) * ∑ u, D.total u := by
  classical
  have hd : (0:ℝ) < 1 / (128 * (1+C)) := by positivity
  have hδ : (1:ℝ) / (128 * (1+C)) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hu (u : Y) : (D.z u u)^2 * (1/2) ≤
      (L:ℝ)^2 / 16 + 256 * (1+C)^2 * (T:ℝ) * D.total u := by
    have h := D.target_bound S hL hC hf u _ hd hδ
    rw [substitute C _ _ _ hC] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := univ) fun u _ => hu u
  rw [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  linarith only [hs, D.square_lower S]

theorem final_bound (D : M.Frame b L) (S : M.Scales T L b)
    (hL : 1 ≤ L) (hT : 1 ≤ T) (hC : 0 ≤ C) (hf : Focused M C T)
    (hn : 0 < Fintype.card Y) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  have hn' : (0:ℝ) < Fintype.card Y := Nat.cast_pos.mpr hn
  have hu := mul_le_mul_of_nonneg_left (D.sum_bound S hL hC hf)
    (Nat.cast_nonneg (α := ℝ) L)
  have hc := mul_le_mul_of_nonneg_left (D.total_bound S hL hT)
    (show 0 ≤ 256 * (1+C)^2 * (T:ℝ) by positivity)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hu, hc]

end Channel.Frame

/-- Testing only the concentrated laws suffices for the matrix obstruction. -/
theorem focused_bound (M : Channel Y X) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hn : 16 * T * 4^L ≤ Fintype.card Y)
    (hdeg : Degree M T) (hf : Focused M C T) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  obtain ⟨b,S⟩ := M.build_scales hT hdeg hn
  obtain ⟨D⟩ := M.build_frame b L
  exact D.final_bound S hL hT hC hf (lt_of_lt_of_le (by positivity) hn)

/-- Even selection after seeing the direction does not save the local test. -/
theorem fisher_bound (M : Channel Y X) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hn : 16 * T * 4^L ≤ Fintype.card Y)
    (hdeg : Degree M T) (hf : Fisher M C T) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 :=
  focused_bound M hT hL hC hn hdeg hf.focused

/-- Finite stochastic emission matrices with adaptive prediction queries. -/
theorem matrix_bound (M : Channel Y X) (f : Y → Table X → ℝ)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hC : 0 ≤ C) (hn : 16 * T * 4^L ≤ Fintype.card Y)
    (hdeg : Degree M T) (hq : LocalReads f T) (hg : Global M f C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  classical
  exact fisher_bound M hT hL hC hn hdeg (masking M hC f hq hg)

end Langford
end

/- Part 30: PrivateMask -/

/-!
For any coupling of two labels with marginal law p, the event on which
both labels equal u has probability at least 2 p(u) - 1. It suffices to
control the loss on that event separately for each u.
-/
noncomputable section
open Finset
namespace Langford

variable {Y X : Type} [Fintype Y] [Fintype X]

noncomputable def DiagonalOn (D : UnitVal → Prop) (M : Channel Y X) (f : Y → Table X → ℝ) (C : ℝ) : Prop :=
  ∀ p : Y → ℝ, Interior p → ∀ b : Table X, (∀ x, D (b x)) → ∀ u : Y,
    (2*p u-1) * (f u b - p u)^2 ≤ C * ∑ x, M.mass p x * ((b x : ℝ) - M.mean p x)^2

theorem GlobalOn.diagonal {D : UnitVal → Prop} {M : Channel Y X} {f : Y → Table X → ℝ}
    {C : ℝ} (hg : GlobalOn D M f C) : DiagonalOn D M f C := by
  intro p hp b hb u
  have hu : p u ≤ 1 :=
    (single_le_sum (f := p) (fun i _ => (hp.1 i).le) (mem_univ u)).trans_eq hp.2
  have h : 2*p u - 1 ≤ p u := by linarith only [hu]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg (f u b - p u))).trans ?_
  refine le_trans ?_ (hg p hp b hb)
  exact single_le_sum (f := fun y => p y * (f y b - p y)^2)
    (fun y _ => mul_nonneg (hp.1 y).le (sq_nonneg _)) (mem_univ u)

private theorem diagonal_tolerance {v C : ℝ} (hv : 0 < v) (hc : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ 1024 * C * ε^2 ≤ v := by
  let ε := v / (1024 * C + v)
  have hd : 0 < 1024 * C + v := by positivity
  have he : 0 < ε := div_pos hv hd
  have h1 : ε ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left (by positivity))
  refine ⟨ε, he, ?_⟩
  calc
    1024 * C * ε^2 ≤ 1024 * C * ε := mul_le_mul_of_nonneg_left
      (by rw [pow_two]; exact mul_le_of_le_one_right he.le h1) (by positivity)
    _ ≤ (1024 * C + v) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv.le) he.le
    _ = v := mul_div_cancel₀ _ hd.ne'

-- Give most of the cost of the cross term to the rounding error.
private theorem diagonal_split (a b c : ℝ) :
    (a-c)^2 ≤ 11 * (a-b)^2 + (11/10) * (b-c)^2 := by
  linarith only [sq_nonneg (10*(a-b) - (b-c))]

private theorem diagonal_compare {a p q z t C ε s : ℝ}
    (hp : 7/8 ≤ p) (hq : (1 - 1/32) * p ≤ q) (ht : 0 < t) (he : q = p + t*z)
    (hε : 1024 * C * ε^2 ≤ t^2 * z^2)
    (h₀ : (2*p-1) * (a-p)^2 ≤ C * ε^2)
    (h₁ : (2*q-1) * (a-q)^2 ≤ C * (11 * ε^2 + (11/10) * (32/31) * t^2 * s)) :
    1/2 * z^2 ≤ C * s := by
  have wp : 2/3 ≤ 2*p-1 := by linarith only [hp]
  have wq : 2/3 ≤ 2*q-1 := by linarith only [hp, hq]
  have h₀' := (mul_le_mul_of_nonneg_right wp (sq_nonneg (a-p))).trans h₀
  have h₁' := (mul_le_mul_of_nonneg_right wq (sq_nonneg (a-q))).trans h₁
  have shift : t^2 * z^2 = (p-q)^2 := by rw [he]; ring
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  linarith only [shift, h₀', h₁', hε, diagonal_split p a q,
    mul_nonneg (sq_nonneg t) (sq_nonneg z)]

private theorem diagonal_mass (M : Channel Y X) {p : Y → ℝ} (hp : Interior p) :
    ∑ x, M.mass p x = 1 := by
  unfold Channel.mass
  rw [sum_comm]
  simp only [← sum_mul, M.col, one_mul, hp.2]

private theorem diagonal_cost [DecidableEq X] (M : Channel Y X)
    (p q z : Y → ℝ) (t ε : ℝ) (hp : Interior p) (hq : Interior q)
    (he : ∀ y, q y = p y + t * z y) (hmin : ∀ y, (1 - 1/32) * p y ≤ q y)
    (Q : Finset X) (b c : Table X)
    (hb : ∀ x, ((b x : ℝ) - M.mean p x)^2 ≤ ε^2)
    (hc : ∀ x, ((c x : ℝ) - M.mean q x)^2 ≤ ε^2) :
    (∑ x, M.mass q x * (((if x ∈ Q then b x else c x : UnitVal) : ℝ) - M.mean q x)^2) ≤
      11 * ε^2 + (11/10) * (32/31) * t^2 * ∑ x ∈ Q, M.score p z x := by
  let K : ℝ := (11/10) * (32/31) * t^2
  calc
    _ ≤ ∑ x, (M.mass q x * (11 * ε^2) + if x ∈ Q then K * M.score p z x else 0) := by
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ Q
      · rw [if_pos hx, if_pos hx]
        have gap : ((b x : ℝ) - M.mean q x)^2 ≤
            11 * ε^2 + (11/10) * (M.mean p x - M.mean q x)^2 := by
          linarith only [hb x, diagonal_split (b x : ℝ) (M.mean p x) (M.mean q x)]
        unfold K
        linarith only [row_bound M p q z t (1/32) hp hq he hmin x,
          mul_le_mul_of_nonneg_left gap (M.mass_pos hq x).le]
      · rw [if_neg hx, if_neg hx, add_zero]
        exact mul_le_mul_of_nonneg_left ((hc x).trans (by linarith only [sq_nonneg ε]))
          (M.mass_pos hq x).le
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, diagonal_mass M hq, one_mul, ← sum_filter, ← mul_sum]
      simp [K]

/-- At a concentrated law, a short perturbation and sufficiently precise
rounding leave enough slack to keep the original multiplier C. -/
theorem diagonal_masking (M : Channel Y X) (D : UnitVal → Prop) (dense : DenseReplies D)
    {C : ℝ} {T : ℕ} (hc : 0 ≤ C) (f : Y → Table X → ℝ) (hq : ReadsOn D f T)
    (hg : DiagonalOn D M f C) : Focused M C T := by
  classical
  intro p hp u hu z hz
  by_cases zero : z u = 0
  · exact ⟨∅, by simp, by simp [zero]⟩
  obtain ⟨t, q, ht, hq', he, hmin⟩ := perturb p z hp hz
    (show (0:ℝ) < 1/32 by norm_num) (by norm_num)
  obtain ⟨ε, hε, htol⟩ := diagonal_tolerance
    (mul_pos (pow_pos ht 2) (sq_pos_of_ne_zero zero)) hc
  obtain ⟨r, hr, _, err⟩ := dense.2 ε hε
  let B (v : Y → ℝ) (hv : Interior v) : Table X := fun x => r (M.bayes v hv x)
  have approx (v : Y → ℝ) (hv : Interior v) (x : X) :
      ((B v hv x : ℝ) - M.mean v x)^2 ≤ ε^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (err (M.bayes v hv x)) 2
  have hb (x : X) : D (B p hp x) := hr _
  obtain ⟨Q, size, replay⟩ := hq u (B p hp) hb
  refine ⟨Q, size, diagonal_compare (a := f u (B p hp)) hu (hmin u) ht (he u) htol ?_ ?_⟩
  · apply (hg p hp (B p hp) hb u).trans
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ ∑ x, M.mass p x * ε^2 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (approx p hp x) (M.mass_pos hp x).le
      _ = _ := by rw [← sum_mul, diagonal_mass M hp, one_mul]
  · let b : Table X := fun x => if x ∈ Q then B p hp x else B q hq' x
    have hD (x : X) : D (b x) := by
      unfold b
      split <;> exact hr _
    have bound := hg q hq' b hD u
    rw [replay b hD (fun _ hx => if_pos hx)] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (diagonal_cost M p q z t ε hp hq' he hmin Q (B p hp) (B q hq')
        (approx p hp) (approx q hq')) hc)

end Langford
end

/- Part 31: Threshold -/

/-!
The quantitative obstruction and unbounded sequence of hard sizes.
One fixed original feature suffices. An algorithm at a given size can use
any feature type, any label-dependent tree, and arbitrary real targets.
-/
noncomputable section
namespace Langford

variable {Y X : Type} [Fintype Y] [DecidableEq X] {C : ℝ} {T L : ℕ}
variable {P : Y → Training X} {d : Y → Decoder X}

/-- The finite, stateful common-endpoint inequality implies the
four-adic bound with the original regret multiplier C. -/
theorem finite_bound (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (large : 16 * T^3 * 4^L ≤ Fintype.card Y)
    (len : FiniteTrainBudget P T) (reads : FiniteReadBudget d T)
    (risk : FiniteGuarantee P d C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  obtain ⟨s, _, M, f, hk, hd, hq, hg⟩ := extract_finite_channel risk len reads
  have hn : 16 * T * 4^L ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact retained_size hk hT large
  exact matrix_bound M f hT hL hC hn hd hq hg

/-- An integer envelope for any fixed constant times the binary logarithm. -/
noncomputable def logBudget (a k : ℕ) : ℕ := a * (k.log2 + 1)

/-- For any starting size a larger instance violates the finite inequality.
Here a and C are fixed before selecting the number of labels. -/
theorem hard_size (C : ℝ) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k L : ℕ, k₀ < k ∧ 1 ≤ L ∧ 1 ≤ logBudget a k ∧
      16 * (logBudget a k)^3 * 4^L ≤ k ∧
      299008 * (1+C)^2 * (logBudget a k : ℝ)^2 < (L:ℝ)^3 := by
  obtain ⟨L, hbase, hL, hn, hgap⟩ := large_instance C (5*a) k₀ (by omega)
  let k : ℕ := 4^(2*L)
  have hk : k = 2^(4*L) := by
    change (2^2)^(2*L) = (2:ℕ)^(4*L)
    rw [← pow_mul]
    congr 1
    omega
  have hlk : k.log2 = 4*L := by rw [hk, Nat.log2_two_pow]
  have bound : logBudget a k ≤ (5*a)*L := by
    rw [logBudget, hlk]
    calc
      _ ≤ a * (5*L) := Nat.mul_le_mul_left a (by omega)
      _ = _ := by ring
  refine ⟨k, L, ?_, hL, ?_, ?_, ?_⟩
  · rw [hk]
    exact lt_of_le_of_lt (by omega : k₀ ≤ 4*L) Nat.lt_two_pow_self
  · exact Nat.mul_pos ha (Nat.succ_pos _)
  · exact le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left bound 3))) hn
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr bound) 2)
      (by positivity)) hgap

/-- Uniform impossibility. Even the binary feature type can be chosen
after k, without a uniform algorithm across different input sizes. -/
theorem finite_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X : Type) [DecidableEq X] (P : Fin k → Training X) (d : Fin k → Decoder X),
        FiniteTrainBudget P (logBudget a k) → FiniteReadBudget d (logBudget a k) →
          ¬ FiniteGuarantee P d C := by
  obtain ⟨k,L,hk,hL,hT,hn,hgap⟩ := hard_size C a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X _ P d len reads risk
  exact (not_lt_of_ge (finite_bound hC hT hL (by simpa using hn) len reads risk)) hgap

end Langford
end

/- Part 32: Endpoints -/

/-!
Only common-state experiments are tested. When the first oracle action
is an emission, failure is forced even on exact returns to the initial state.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y : Type} [DecidableEq X] [Fintype Y]
variable {P : Y → Training X} {d : Y → Decoder X} {C : ℝ} {L T : ℕ}

theorem machine_bound (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (large : 16 * T^3 * 4^L ≤ Fintype.card Y)
    (len : MachineTrainBudget P T) (reads : FiniteReadBudget d T)
    (risk : MachineGuarantee P d C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 :=
  finite_bound hC hT hL large len.finite reads risk.finite

theorem cyclic_bound (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (large : 16 * T^3 * 4^L ≤ Fintype.card Y) (first : TrainsFirst P)
    (len : MachineTrainBudget P T) (reads : FiniteReadBudget d T)
    (risk : CyclicGuarantee P d C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 :=
  finite_bound hC hT hL large len.finite reads (risk.finite first)

/-- Conditional squared loss. The number of labels is chosen before the
feature type or either algorithm. Neither the number of training reads
nor the computational work between calls is restricted. -/
theorem deterministic_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X : Type) [DecidableEq X] (P : Fin k → Training X) (d : Fin k → Decoder X),
        MachineTrainBudget P (logBudget a k) → FiniteReadBudget d (logBudget a k) →
          (¬ MachineGuarantee P d C) ∧
          (TrainsFirst P → ¬ CyclicGuarantee P d C) ∧
          (¬ PooledGuarantee P d C) := by
  obtain ⟨k, hk, fail⟩ := finite_impossible C hC a k₀ ha
  refine ⟨k,hk,?_⟩
  intro X _ P d len reads
  have impossible := fail X P d len.finite reads
  exact ⟨fun risk => impossible risk.finite, fun first risk => impossible (risk.finite first),
    fun pool => impossible (finiteGuarantee_iff.mpr ((pooledGuarantee_iff P d C).mp pool))⟩

/-- A comparison evaluated only on finite machines, with the literal
unconditional scalar mean in place of conditional binary means. -/
noncomputable def ScalarMachineGuarantee (cyclic : Bool) (P : Y → Training X)
    (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (m : StateOracle (X × UnitVal) X) (a : I → Record X) (l : ℕ) (s : m.State),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.scalarRisk a p (m.read s)

theorem scalar_machine_impossible (cyclic : Bool) (first : cyclic = true → TrainsFirst P)
    (hbig : 2 * T^2 < Fintype.card Y) (len : MachineTrainBudget P T) :
    ¬ ScalarMachineGuarantee cyclic P d C := by
  intro risk
  apply finite_scalar_impossible (d := d) (C := C) hbig len.finite
  intro I _ e he o a l b ho hb hl endpoints p hp
  obtain ⟨m, s, out, reset, _, ends⟩ :=
    replay_machine_experiment e o a l b ho hb hl endpoints cyclic first
  have h := risk I e he m a l s reset hl ends p hp
  rwa [out] at h

end Langford
end

/- Part 33: Robust -/

/-!
A finite, dyadic adversary. The local test at concentrated laws preserves
the original multiplier. No comparison with a real-valued training target
is tied on the experiment witnessing failure.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y S U : Type} [DecidableEq X] [Fintype Y]
variable {L T : ℕ} {C : ℝ} {cyclic : Bool}

theorem grid_bound {P : Y → Training X} {d : Y → Decoder X}
    (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L) (large : 16 * T^3 * 4^L ≤ Fintype.card Y)
    (first : cyclic = true → TrainsFirst P)
    (len : GridTrainBudget P T) (reads : DenseReadBudget Dyadic d T)
    (risk : GridGuarantee cyclic P d C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  obtain ⟨s, _, M, f, hk, hd, hq, hg⟩ :=
    extract_grid_channel cyclic hC risk first len reads
  have hn : 16 * T * 4^L ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact retained_size hk hT large
  exact focused_bound M hT hL hC hn hd
    (diagonal_masking M Dyadic dense_dyadic hC f hq hg.diagonal)

/-- Failure for a single label size that works for every choice of the
feature type and of the two deterministic trees. -/
theorem grid_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X : Type) [DecidableEq X] (P : Fin k → Training X) (d : Fin k → Decoder X),
        GridTrainBudget P (logBudget a k) → DenseReadBudget Dyadic d (logBudget a k) →
          ∀ cyclic : Bool, (cyclic = true → TrainsFirst P) → ¬ GridGuarantee cyclic P d C := by
  obtain ⟨k,L,hk,hL,hT,hn,hgap⟩ := hard_size C a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X _ P d len reads cy first risk
  have bound := grid_bound hC hT hL (by simpa using hn) first len reads risk
  exact (not_lt_of_ge bound) hgap

/-- A training routine can have any configuration space. Only runs on
actual finite oracles must terminate within the budget. -/
noncomputable def BoundedTraining (A : Trainer Y (X × UnitVal) X S) (T : ℕ) : Prop :=
  ∀ y (V : Type) (m : GridOracle X V), ∃ n out r,
    A.Run m.policy (A.start y) [] n out r ∧ 0 < out.length ∧ n ≤ T

noncomputable def BoundedPrediction (B : Predictor Y X U) (T : ℕ) : Prop :=
  ∀ y b, FiniteTable b → (∀ x, Dyadic (b x)) →
    ∃ v r, B.Run b (B.start y) v r ∧ r.length ≤ T

noncomputable def StartsByTraining (A : Trainer Y (X × UnitVal) X S) : Prop :=
  ∀ y, ∃ a s, A.step (A.start y) = .emit a s

/-- The original loss comparison on bounded terminating executions with
a common endpoint. The training run records all updates and reads. -/
noncomputable def OperationalGuarantee (cyclic : Bool)
    (A : Trainer Y (X × UnitVal) X S) (B : Predictor Y X U) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V) (v : I → UnitVal),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (∃ n r, A.Run m.policy (A.start (e i)) [] n (out i) r) ∧
        (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
        ∃ r, B.Run (m.read s) (B.start (e i)) (v i) r) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((v i : ℝ) - p i)^2 ≤ C * Record.binaryRisk out p (m.read s)

variable {A : Trainer Y (X × UnitVal) X S} {B : Predictor Y X U}

omit [Fintype Y] in
theorem BoundedTraining.grid (len : BoundedTraining A T) : GridTrainBudget (A.tree T) T := by
  intro y V m
  obtain ⟨n, out, r, run, hpos, cap⟩ := len y V m
  rw [(Trainer.tree_correct run cap).1]
  have counts := run.account
  simp only [List.length_nil] at counts
  exact ⟨hpos, by omega⟩

omit [Fintype Y] [DecidableEq X] in
theorem BoundedPrediction.reads (reads : BoundedPrediction B T) :
    DenseReadBudget Dyadic (B.tree T) T := by
  intro y b hb hd
  obtain ⟨v, r, run, cap⟩ := reads y b hb hd
  rw [(Predictor.tree_correct run cap).2]
  exact cap

omit [Fintype Y] in
theorem OperationalGuarantee.grid (risk : OperationalGuarantee cyclic A B C)
    (len : BoundedTraining A T) (reads : BoundedPrediction B T) :
    GridGuarantee cyclic (A.tree T) (B.tree T) C := by
  intro I _ e he V m out l s reset hl ends p hp
  let answers := fun i => (B.tree T (e i)).eval (m.read s)
  refine risk I e he V m out l s answers reset hl ?_ p hp
  intro i
  obtain ⟨n, a, r, run, _, cap⟩ := len (e i) V m
  obtain ⟨v, q, test, bound⟩ := reads (e i) (m.read s) (m.small s) (m.legal s)
  have eq : a = out i := (Trainer.tree_correct run cap).1.symm.trans (ends i).1
  refine ⟨⟨n, r, eq ▸ run⟩, (ends i).2.1, (ends i).2.2.1, (ends i).2.2.2, q, ?_⟩
  unfold answers
  rw [(Predictor.tree_correct test bound).1]
  exact test

theorem operational_bound (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (large : 16 * T^3 * 4^L ≤ Fintype.card Y)
    (first : cyclic = true → StartsByTraining A)
    (len : BoundedTraining A T) (reads : BoundedPrediction B T)
    (risk : OperationalGuarantee cyclic A B C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 :=
  grid_bound hC hT hL large (fun h => Trainer.first_emit hT (first h))
    len.grid reads.reads (risk.grid len reads)

/-- No pair of deterministic routines with uniformly logarithmic call
budgets works at all large sizes. This holds already for dyadic oracles
on tie-free experiments with equal lengths and identical terminal states. -/
theorem operational_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (Fin k) X U),
        BoundedTraining A (logBudget a k) → BoundedPrediction B (logBudget a k) →
          ∀ cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ¬ OperationalGuarantee cyclic A B C := by
  obtain ⟨k, hk, fail⟩ := grid_impossible C hC a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B len reads cy first risk
  have pos : 0 < logBudget a k := Nat.mul_pos ha (Nat.succ_pos _)
  exact fail X (A.tree _) (B.tree _) len.grid reads.reads cy
    (fun h => Trainer.first_emit pos (first h)) (risk.grid len reads)

end Langford
end

/- Part 34: DenseScalar -/

/-!
The scalar reading with replies in a dense subset of the unit interval.
A fixed rounding map separates training histories. After selection, the
common terminal reply can be chosen to any required precision because
that map fixes every legal reply. Each comparison uses the same decoder
output for both laws, with no assumption about continuity or read count.
-/
noncomputable section
open Finset
namespace Langford

variable {I X Y : Type}

/-- Only finite lookup experiments with legal replies are tested. -/
noncomputable def DenseScalarGuarantee [DecidableEq X] (D : UnitVal → Prop)
    (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      FinitePolicy o → FiniteTable b → (∀ h x, D (o h x)) → (∀ x, D (b x)) →
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval b) : ℝ) - p i)^2 ≤ C * Record.scalarRisk a p b

variable {D : UnitVal → Prop} {P : Y → Training X} {d : Y → Decoder X} {T : ℕ} {C : ℝ}
  {r : UnitVal → UnitVal} [DecidableEq X]

/-- Arbitrary auxiliary policies can be replayed on one finite rectangle.
    Regret is evaluated at the mapped table seen by the original routines. -/
theorem DenseScalarGuarantee.mapped (risk : DenseScalarGuarantee D P d C) (hr : ∀ a, D (r a))
    (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    [Fintype I] (e : I → Y) (he : Function.Injective e)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X)
    (hl : 0 < l) (ends : ∀ i, ((P (e i)).mapReply r).run o [] = a i ∧
      (a i).length = l ∧ o (a i) = b)
    (p : I → ℝ) (hp : Interior p) :
    ∑ i, p i * (((((d (e i)).mapReply r).eval b) : ℝ) - p i)^2 ≤
      C * Record.scalarRisk a p (applyReply r b) := by
  obtain ⟨o', b', ho', hb', ends', eval_eq, rows_eq⟩ :=
    replay_finite_experiment (P := fun y => (P y).mapReply r)
      (fun y => (d y).mapReply r) e o a l b ends
  have same (i : I) : (P (e i)).run (applyPolicy r o') [] = a i ∧
      (a i).length = l ∧ applyPolicy r o' (a i) = applyReply r b' := by
    obtain ⟨run, len, final⟩ := ends' i
    exact ⟨(Train.run_mapReply _ _ _ _).symm.trans run, len, congrArg (applyReply r) final⟩
  have loss : Record.scalarRisk a p (applyReply r b') = Record.scalarRisk a p (applyReply r b) := by
    apply sum_congr rfl
    intro x hx
    simp only [applyReply, rows_eq x hx]
  have h := risk I e he (applyPolicy r o') a l (applyReply r b') (ho'.applyPolicy hz)
    (hb'.applyReply hz) (fun _ _ => hr _) (fun _ => hr _) hl same p hp
  simp only [← Decoder.eval_mapReply, eval_eq, loss] at h
  exact h

namespace Record

theorem scalarRisk_constant [Fintype I] (a : I → Record X) (hl : ∀ i, 0 < (a i).length)
    {p : I → ℝ} (hp : Interior p) (v : UnitVal) :
    scalarRisk a p (fun _ => v) = ((v : ℝ) - scalarMean a p)^2 := by
  have hs : ∑ x ∈ unionRows a, mass a p x = 1 := by
    rw [← sum_coe_sort]
    change ∑ x, (channel a hl).mass p x = 1
    unfold Channel.mass
    rw [sum_comm]
    simp only [← sum_mul, Channel.col, one_mul, hp.2]
  unfold scalarRisk
  rw [← sum_mul, hs, one_mul]

end Record

/-- On a constant terminal table the risk is the squared error of one reply.
Finite replay needs that value only on the training rows and decoder reads. -/
theorem DenseScalarGuarantee.error_at_constant (risk : DenseScalarGuarantee D P d C) (hc : 0 ≤ C)
    (hr : ∀ a, D (r a)) (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    [Fintype I] (e : I → Y) (inj : Function.Injective e)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (v : UnitVal)
    (hl : 0 < l) (same : ∀ i, ((P (e i)).mapReply r).run o [] = a i ∧
      (a i).length = l ∧ o (a i) = fun _ => v)
    (p : I → ℝ) (hp : Interior p) (j : I) {ε : ℝ}
    (he : |(r v : ℝ) - Record.scalarMean a p| ≤ ε) :
    p j * (((((d (e j)).mapReply r).eval (fun _ => v)) : ℝ) - p j)^2 ≤ C * ε^2 := by
  have bound := risk.mapped hr hz e inj o a l (fun _ => v) hl same p hp
  have eq : Record.scalarRisk a p (applyReply r (fun _ => v)) =
      ((r v : ℝ) - Record.scalarMean a p)^2 :=
    Record.scalarRisk_constant a (fun i => hl.trans_eq (same i).2.1.symm) hp (r v)
  rw [eq] at bound
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (he.trans (le_abs_self _))) hc))
  exact single_le_sum
    (f := fun i => p i * (((((d (e i)).mapReply r).eval (fun _ => v)) : ℝ) - p i)^2)
    (fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)) (mem_univ j)

theorem DenseScalarGuarantee.error_at_common_history (risk : DenseScalarGuarantee D P d C) (hc : 0 ≤ C)
    (hr : ∀ a, D (r a)) (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε)
    [Fintype I] (e : I → Y) (inj : Function.Injective e) (h : Record X) (hl : 0 < h.length)
    (same : ∀ i, ((P (e i)).mapReply r).run Record.scalarPolicy [] = h)
    (p : I → ℝ) (hp : Interior p) (j : I) :
    p j * (((((d (e j)).mapReply r).eval (Record.scalarPolicy h)) : ℝ) - p j)^2 ≤ C * ε^2 := by
  let v : UnitVal := ⟨Record.targetMean h, Record.targetMean_bounds h⟩
  apply risk.error_at_constant hc hr hz e inj Record.scalarPolicy (fun _ => h) h.length v hl
    (fun i => ⟨same i, rfl, rfl⟩) p hp j
  simp only [Record.scalarMean, ← sum_mul, hp.2, one_mul]
  exact he v

theorem DenseScalarGuarantee.rounded_injective (risk : DenseScalarGuarantee D P d C) (hc : 0 ≤ C)
    (hr : ∀ a, D (r a)) (hz : r ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε) (small : 6 * C * ε^2 < 1/4)
    (pos : ∀ y, 0 < (((P y).mapReply r).run Record.scalarPolicy []).length) :
    Function.Injective (fun y => ((P y).mapReply r).run Record.scalarPolicy []) := by
  intro y z eq
  by_contra ne
  let h := ((P y).mapReply r).run Record.scalarPolicy []
  let v : ℝ := ((d y).mapReply r).eval (Record.scalarPolicy h)
  have point : 1 * (v - 1)^2 ≤ C * ε^2 :=
    risk.error_at_common_history hc hr hz he (fun _ : Unit => y)
      (fun _ _ _ => Subsingleton.elim _ _) h (pos y) (fun _ => rfl)
      (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩ ()
  let e := fun i : Bool => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, ((P (e i)).mapReply r).run Record.scalarPolicy [] = h := by
    intro i
    cases i
    · exact eq.symm
    · exact rfl
  have fair : 1/2 * (v - 1/2)^2 ≤ C * ε^2 :=
    risk.error_at_common_history hc hr hz he e inj h (pos y) same
      (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩ true
  linarith only [point, fair, small, sq_nonneg ((v - 1) + (v - 1/2))]

/-- Two distinct positive coordinates require incompatible outputs once the
error tolerance is small enough. Multiplying by both weights avoids dividing
by a potentially very small probability. -/
theorem coordinate_gap {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ C) (hne : p ≠ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, p * (v-p)^2 ≤ C * ε^2 → q * (v-q)^2 ≤ C * ε^2 → False := by
  let s := p * q * (p-q)^2
  let K := 2 * (p+q) * C
  have hs : 0 < s := mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hk : 0 ≤ K := by unfold K; positivity
  let ε := s / (1 + K + s)
  have hz : 0 < 1 + K + s := by positivity
  have he : 0 < ε := div_pos hs hz
  have small : ε < 1 := (div_lt_one hz).mpr (by linarith only [hk])
  have strict : K * ε^2 < s := calc
    _ ≤ K * ε := mul_le_mul_of_nonneg_left (by
      rw [pow_two]
      exact mul_le_of_le_one_right he.le small.le) hk
    _ < ε * (1 + K + s) := by
      rw [mul_comm K]
      exact mul_lt_mul_of_pos_left (by linarith only [hs]) he
    _ = s := div_mul_cancel₀ _ hz.ne'
  refine ⟨ε, he, ?_⟩
  intro v hv hw
  have sq : (p-q)^2 ≤ 2 * ((v-p)^2 + (v-q)^2) := by
    linarith only [sq_nonneg ((v-p) + (v-q))]
  apply (not_le.mpr strict)
  calc
    s ≤ p * q * (2 * ((v-p)^2 + (v-q)^2)) :=
      mul_le_mul_of_nonneg_left sq (mul_pos hp hq).le
    _ = 2 * q * (p * (v-p)^2) + 2 * p * (q * (v-q)^2) := by ring
    _ ≤ 2 * q * (C * ε^2) + 2 * p * (C * ε^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = K * ε^2 := by unfold K; ring

/-- A dense set of legal replies suffices to refute the scalar guarantee.
The number of decoder reads is unrestricted. -/
theorem dense_scalar_impossible [Fintype Y] (D : UnitVal → Prop) (dense : DenseReplies D)
    (hc : 0 ≤ C) (hbig : 2 * T^2 < Fintype.card Y) (len : DenseTrainBudget D P T) :
    ¬ DenseScalarGuarantee D P d C := by
  intro risk
  obtain ⟨r, hr, fixes, approx⟩ := dense.2 (1 / (16 * (1 + C))) (by positivity)
  have hz := fixes _ dense.1
  have lens := (len.mapped hr hz).all
  let pr := fun y => (P y).mapReply r
  obtain ⟨s, g, l, size, hl, realize⟩ :=
    select_paths (fun y o => (pr y).run o []) lens (Train.causal pr) Record.scalarPolicy
      (risk.rounded_injective hc hr hz approx (collision_margin hc) (fun y => (lens y _).1))
  have h3 : Fintype.card (Fin 3) ≤ s.card := by
    rw [Fintype.card_fin]
    by_contra h
    have hs : s.card ≤ 2 := by omega
    rw [mul_comm] at hbig
    exact (not_le.mpr hbig) (size.trans (Nat.mul_le_mul_left _ hs))
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset h3
  have mem (i : Fin 3) : e i ∈ s := he ⟨i,rfl⟩
  let a : Fin 3 → Record X := fun i => g (e i)
  apply scalar_collision (fun i => Record.targetMean (a i)) (fun _ => Record.targetMean_bounds _)
  intro p q hp hq eq
  change Record.scalarMean a p = Record.scalarMean a q at eq
  funext i
  by_contra hne
  obtain ⟨η, hη, gap⟩ := coordinate_gap (hp.1 i) (hq.1 i) hc hne
  obtain ⟨round, legal, _, err⟩ := dense.2 η hη
  let μ : UnitVal := ⟨Record.scalarMean a p, Record.scalarMean_bounds a hp⟩
  let v := round μ
  have hpv : |(r v : ℝ) - Record.scalarMean a p| ≤ η := by
    rw [fixes v (legal μ)]
    exact err μ
  have hqv : |(r v : ℝ) - Record.scalarMean a q| ≤ η := eq ▸ hpv
  obtain ⟨o, ho⟩ := realize (fun _ => v)
  have same (j : Fin 3) : ((P (e j)).mapReply r).run o [] = a j ∧
      (a j).length = l ∧ o (a j) = fun _ => v :=
    ⟨(ho _ (mem j)).1, hl _ (mem j), (ho _ (mem j)).2⟩
  have pos : 0 < l := by
    rw [← (same 0).2.1, ← (same 0).1]
    exact (lens _ _).1
  exact gap _
    (risk.error_at_constant hc hr hz e e.injective o a l v pos same p hp i hpv)
    (risk.error_at_constant hc hr hz e e.injective o a l v pos same q hq i hqv)

variable {cyclic : Bool}

/-- The same scalar comparison restricted to finite-state machines. -/
noncomputable def DenseMachineScalarGuarantee (D : UnitVal → Prop) (cyclic : Bool)
    (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (m : StateOracle (X × UnitVal) X) (a : I → Record X) (l : ℕ) (s : m.State),
      (∀ q x, D (m.read q x)) → (cyclic = true → s = m.start) →
      0 < l → (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧ m.after (a i) = s) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.scalarRisk a p (m.read s)

theorem DenseMachineScalarGuarantee.finite (risk : DenseMachineScalarGuarantee D cyclic P d C)
    (first : cyclic = true → TrainsFirst P) : DenseScalarGuarantee D P d C := by
  intro I _ e he o a l b ho hb legal legalB hl endpoints p hp
  obtain ⟨m, s, out, reset, values, ends⟩ :=
    replay_machine_on e o a l b ho hb legal legalB hl endpoints cyclic first
  have bound := risk I e he m a l s values reset hl ends p hp
  rw [out] at bound
  exact bound

theorem dense_machine_scalar_impossible [Fintype Y] (D : UnitVal → Prop) (cyclic : Bool)
    (dense : DenseReplies D) (hc : 0 ≤ C) (hbig : 2 * T^2 < Fintype.card Y)
    (first : cyclic = true → TrainsFirst P) (len : DenseMachineTrainBudget D P T) :
    ¬ DenseMachineScalarGuarantee D cyclic P d C :=
  fun risk => dense_scalar_impossible D dense hc hbig len.finite (risk.finite first)

end Langford
end

/- Part 35: GridScalar -/

/-!
The scalar obstruction persists for dyadic finite-state oracles whose
training updates use only finitely many comparisons. The guarantee need
only cover experiments on which every comparison avoids a tie.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y : Type} [DecidableEq X]

noncomputable def GridScalarGuarantee (cyclic : Bool) (P : Y → Training X) (d : Y → Decoder X) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (S : Type) (m : GridOracle X S) (a : I → Record X) (l : ℕ) (s : S),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (P (e i)).run m.policy [] = a i ∧ (a i).length = l ∧
        m.after (a i) = s ∧ m.tieFree (a i)) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((((d (e i)).eval (m.read s)) : ℝ) - p i)^2 ≤
          C * Record.scalarRisk a p (m.read s)

variable {P : Y → Training X} {d : Y → Decoder X} {C : ℝ} {T : ℕ} {cyclic : Bool}

theorem GridScalarGuarantee.machine (risk : GridScalarGuarantee cyclic P d C) :
    DenseMachineScalarGuarantee Dyadic cyclic P d C := by
  intro I _ e he m a l s legal reset hl ends p hp
  obtain ⟨g, start, read, rep⟩ := realize_grid_experiment (fun i => P (e i)) m legal
  have ends' (i : I) : (P (e i)).run g.policy [] = a i ∧ (a i).length = l ∧
      g.after (a i) = s ∧ g.tieFree (a i) := by
    obtain ⟨run, len, state⟩ := ends i
    have same := rep i
    rw [run] at same
    exact ⟨same.1, len, same.2.1.trans state, same.2.2⟩
  have h := risk I e he m.State g a l s (fun hc => (reset hc).trans start.symm) hl ends' p hp
  rw [read] at h
  exact h

theorem grid_scalar_impossible [Fintype Y] (cyclic : Bool) (hc : 0 ≤ C)
    (hbig : 2 * T^2 < Fintype.card Y) (first : cyclic = true → TrainsFirst P)
    (len : GridTrainBudget P T) : ¬ GridScalarGuarantee cyclic P d C :=
  fun risk => dense_machine_scalar_impossible Dyadic cyclic dense_dyadic hc hbig first
    len.machine risk.machine

end Langford
end

/- Part 36: OpScalar -/

/-!
Operational version of the obstruction for the unconditional scalar mean.
Training and prediction may have different budgets. The prediction budget
plays no role in the required number of labels.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y S U : Type} [DecidableEq X]
variable {T R : ℕ} {C : ℝ} {cyclic : Bool}

/-- The scalar comparison on common endpoints of actual executions. -/
noncomputable def OperationalScalarGuarantee (cyclic : Bool)
    (A : Trainer Y (X × UnitVal) X S) (B : Predictor Y X U) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V) (v : I → UnitVal),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (∃ n r, A.Run m.policy (A.start (e i)) [] n (out i) r) ∧
        (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
        ∃ r, B.Run (m.read s) (B.start (e i)) (v i) r) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((v i : ℝ) - p i)^2 ≤ C * Record.scalarRisk out p (m.read s)

variable {A : Trainer Y (X × UnitVal) X S} {B : Predictor Y X U}

theorem OperationalScalarGuarantee.grid (risk : OperationalScalarGuarantee cyclic A B C)
    (train : BoundedTraining A T) (pred : BoundedPrediction B R) :
    GridScalarGuarantee cyclic (A.tree T) (B.tree R) C := by
  intro I _ e he V m a l s reset hl ends p hp
  let v := fun i => (B.tree R (e i)).eval (m.read s)
  refine risk I e he V m a l s v reset hl ?_ p hp
  intro i
  obtain ⟨eq, len, term, ties⟩ := ends i
  obtain ⟨n, out, r, run, _, small⟩ := train (e i) V m
  obtain ⟨u, q, dec, short⟩ := pred (e i) _ (m.small s) (m.legal s)
  refine ⟨⟨n, r, ?_⟩, len, term, ties, q, ?_⟩
  · rw [← eq, (Trainer.tree_correct run small).1]
    exact run
  · unfold v
    rw [(Predictor.tree_correct dec short).1]
    exact dec

theorem operational_scalar_exclusion [Fintype Y] (hC : 0 ≤ C) (hT : 1 ≤ T)
    (large : 2 * T^2 < Fintype.card Y) (first : cyclic = true → StartsByTraining A)
    (train : BoundedTraining A T) (pred : BoundedPrediction B R) :
    ¬ OperationalScalarGuarantee cyclic A B C := by
  intro risk
  have start : cyclic = true → TrainsFirst (A.tree T) :=
    fun h => Trainer.first_emit hT (first h)
  exact grid_scalar_impossible cyclic hC large start train.grid (risk.grid train pred)

/-- The single hard size works for all finite prediction budgets. -/
theorem operational_scalar_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (Fin k) X U) (R : ℕ),
        BoundedTraining A (logBudget a k) → BoundedPrediction B R →
          ∀ cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ¬ OperationalScalarGuarantee cyclic A B C := by
  obtain ⟨k, L, hk, _, hT, hn, _⟩ := hard_size C a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B R train pred cy first
  refine operational_scalar_exclusion hC hT ?_ first train pred
  rw [Fintype.card_fin]
  let T := logBudget a k
  have hs : 0 < T^2 := pow_pos hT 2
  have h₁ : T^2 ≤ T^3 := by
    rw [pow_succ T 2]
    simpa only [mul_one] using Nat.mul_le_mul_left (T^2) hT
  have h₂ : 16 * T^3 ≤ 16 * T^3 * 4^L := by
    have hpow : 1 ≤ 4^L := pow_pos (by decide : (0 : ℕ) < 4) L
    simpa only [mul_one] using Nat.mul_le_mul_left (16 * T^3) hpow
  exact lt_of_lt_of_le (by omega : 2 * T^2 < 16 * T^3) (h₂.trans hn)

end Langford
end

/- Part 37: Explicit -/

/-!
An explicit existence statement on a subset of the original labels.
The same finite-state oracle and distribution violate both interpretations
of the sampling rule. The witness contains actual executions and budgets.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y S U : Type} [DecidableEq X]

/-- The operational comparison with a pooled law of all emissions. -/
noncomputable def OperationalPooledGuarantee (cyclic : Bool)
    (A : Trainer Y (X × UnitVal) X S) (B : Predictor Y X U) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V) (v : I → UnitVal),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (∃ n r, A.Run m.policy (A.start (e i)) [] n (out i) r) ∧
        (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
        ∃ r, B.Run (m.read s) (B.start (e i)) (v i) r) →
      ∀ p : I → ℝ, Interior p →
        ∑ i, p i * ((v i : ℝ) - p i)^2 ≤ C * Record.pooledBinaryRisk out p (m.read s)

theorem operationalPooledGuarantee_iff (cyclic : Bool) (A : Trainer Y (X × UnitVal) X S)
    (B : Predictor Y X U) (C : ℝ) :
    OperationalPooledGuarantee cyclic A B C ↔ OperationalGuarantee cyclic A B C := by
  constructor
  · intro risk I _ e he V m out l s v reset hl ends p hp
    have h := risk I e he V m out l s v reset hl ends p hp
    rwa [Record.pooledBinaryRisk_eq out hp (fun i => (ends i).2.1) (m.read s)] at h
  · intro risk I _ e he V m out l s v reset hl ends p hp
    rw [Record.pooledBinaryRisk_eq out hp (fun i => (ends i).2.1) (m.read s)]
    exact risk I e he V m out l s v reset hl ends p hp

theorem operational_pooled_impossible (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (Fin k) X U),
        BoundedTraining A (logBudget a k) → BoundedPrediction B (logBudget a k) →
          ∀ cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ¬ OperationalPooledGuarantee cyclic A B C := by
  obtain ⟨k, hk, fail⟩ := operational_impossible C hC a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B len reads cy first risk
  exact fail X S U A B len reads cy first ((operationalPooledGuarantee_iff cy A B C).mp risk)

private theorem label_support {I : Type} [Fintype I] (e : I → Y) (he : Function.Injective e) :
    ∃ (J : Finset Y) (g : ↥J ≃ I), ∀ y : J, e (g y) = y.val := by
  classical
  let J := univ.image e
  let f : I → J := fun i => ⟨e i, mem_image_of_mem e (mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => he (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨i, _, eq⟩ := mem_image.mp y.property
    exact ⟨i, Subtype.ext eq⟩
  let E := Equiv.ofBijective f hf
  exact ⟨J, E.symm, fun y => congrArg Subtype.val (E.apply_symm_apply y)⟩

namespace Record

/-- Replacing the support enumeration by the actual labels preserves
all occupied rows and their masses and moments. -/
theorem binaryRisk_reindex {I J : Type} [Fintype I] [Fintype J]
    (g : J ≃ I) (a : I → Record X) (p : I → ℝ) (b : Table X) :
    binaryRisk (fun j => a (g j)) (fun j => p (g j)) b = binaryRisk a p b := by
  have rows_eq : unionRows (fun j => a (g j)) = unionRows a := by
    ext x
    simp only [unionRows, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨g j, h⟩
    · rintro ⟨i,h⟩
      exact ⟨g.symm i, by rwa [g.apply_symm_apply]⟩
  have mass_eq (x : X) : mass (fun j => a (g j)) (fun j => p (g j)) x = mass a p x :=
    g.sum_comp (fun i => freq (a i) x * p i)
  have first_eq (x : X) :
      firstMoment (fun j => a (g j)) (fun j => p (g j)) x = firstMoment a p x :=
    g.sum_comp (fun i => moment (a i) x * p i)
  simp only [binaryRisk, rows_eq, mass_eq, first_eq]

end Record

/-- At one fixed size above any requested threshold, every proposed pair
admits a finite counterexample with one common terminal state. The support
is a subset of the original labels. Every probability on it is positive.
The same records and replies certify a strict gap under both sampling laws. -/
theorem operational_counterexample (C : ℝ) (hC : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (Fin k) X U),
        BoundedTraining A (logBudget a k) → BoundedPrediction B (logBudget a k) →
          ∀ cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ∃ (J : Finset (Fin k)) (V : Type) (m : GridOracle X V) (out : J → Record X)
              (l : ℕ) (s : V) (v : J → UnitVal) (p : J → ℝ),
              (cyclic = true → s = m.start) ∧ 0 < l ∧ Interior p ∧
              (∀ y : J, (out y).length = l ∧ m.after (out y) = s ∧ m.tieFree (out y) ∧
                (∃ n r, A.Run m.policy (A.start y.val) [] n (out y) r ∧ n ≤ logBudget a k) ∧
                (∃ q, B.Run (m.read s) (B.start y.val) (v y) q ∧ q.length ≤ logBudget a k)) ∧
              Record.pooledBinaryRisk out p (m.read s) = Record.binaryRisk out p (m.read s) ∧
              C * Record.binaryRisk out p (m.read s) < ∑ y, p y * ((v y : ℝ) - p y)^2 := by
  obtain ⟨k, hk, fail⟩ := grid_impossible C hC a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B len reads cy first
  let T := logBudget a k
  have pos : 0 < T := Nat.mul_pos ha (Nat.succ_pos _)
  have start : cy = true → TrainsFirst (A.tree T) :=
    fun h => Trainer.first_emit pos (first h)
  by_contra no
  apply fail X (A.tree T) (B.tree T) len.grid reads.reads cy start
  intro I _ e he V m out l s reset hl ends p hp
  apply le_of_not_gt
  intro strict
  obtain ⟨J, g, eg⟩ := label_support e he
  let v := fun i => (B.tree T (e i)).eval (m.read s)
  have law : Interior (fun y => p (g y)) :=
    ⟨fun y => hp.1 (g y), (g.sum_comp p).trans hp.2⟩
  apply no
  refine ⟨J, V, m, (fun y => out (g y)), l, s, (fun y => v (g y)), (fun y => p (g y)),
    reset, hl, law, ?_, ?_, ?_⟩
  · intro y
    have end_at := ends (g y)
    rw [eg y] at end_at
    obtain ⟨n, record, r, run, _, cap⟩ := len y.val V m
    obtain ⟨u, q, test, bound⟩ := reads y.val (m.read s) (m.small s) (m.legal s)
    have eq : record = out (g y) := (Trainer.tree_correct run cap).1.symm.trans end_at.1
    refine ⟨end_at.2.1, end_at.2.2.1, end_at.2.2.2, ⟨n, r, ?_, cap⟩, q, ?_, bound⟩
    · change A.Run m.policy (A.start y.val) [] n (out (g y)) r
      rwa [← eq]
    · change B.Run (m.read s) (B.start y.val) ((B.tree T (e (g y))).eval (m.read s)) q
      rw [eg y, (Predictor.tree_correct test bound).1]
      exact test
  · exact Record.pooledBinaryRisk_eq _ law (fun y => (ends (g y)).2.1) _
  · rw [Record.binaryRisk_reindex g out p (m.read s)]
    exact strict.trans_eq (g.sum_comp (fun i => p i * ((v i : ℝ) - p i)^2)).symm

end Langford
end

/- Part 38: Interaction -/

/-!
A single deterministic interaction may emit training records, make adaptive
reads and retain arbitrary private information until returning an answer.
For the selected histories, every read before the common length is fixed.
Only the later reads depend on the common table. The total number of reads
is a valid upper bound on the size of the resulting adaptive query set.
-/
noncomputable section
open Finset
namespace Langford
variable {H X I : Type}

namespace Train

/-- Recorded reads are unchanged when all their replies are unchanged. -/
theorem probes_replay (P : Train H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ p ∈ P.probes o h, o' p.1 p.2 = o p.1 p.2) :
    P.probes o' h = P.probes o h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih _ agree
  | read x next ih =>
    simp only [probes, List.mem_cons] at agree
    have eq : o' h x = o h x := agree (h, x) (Or.inl rfl)
    simp only [probes, eq]
    exact congrArg (List.cons (h, x)) (ih (o h x) h (fun p hp => agree p (Or.inr hp)))

theorem probes_between (P : Train H X) (o : Policy H X) (h : List H) :
    ∀ p ∈ P.probes o h, h <+: p.1 ∧ p.1 <+: P.run o h := by
  induction P generalizing h with
  | stop => simp [probes]
  | emit a next ih =>
    intro p hp
    obtain ⟨lo, hi⟩ := ih (h ++ [a]) p hp
    exact ⟨(List.prefix_append h [a]).trans lo, hi⟩
  | read x next ih =>
    intro p hp
    simp only [probes, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨List.prefix_refl h, (next (o h x)).extends_history o h⟩
    · exact ih (o h x) h p hp

end Train

inductive Interaction (H X : Type) where
  | stop (v : UnitVal)
  | emit (a : H) (next : Interaction H X)
  | read (x : X) (next : UnitVal → Interaction H X)

namespace Interaction

/-- Erase only the returned answer, retaining every read including those
made after the last training update. -/
noncomputable def train : Interaction H X → Train H X
  | .stop _ => .stop
  | .emit a next => .emit a next.train
  | .read x next => .read x (fun v => (next v).train)

noncomputable def answer : Interaction H X → Policy H X → List H → UnitVal
  | .stop v, _, _ => v
  | .emit a next, o, h => next.answer o (h ++ [a])
  | .read x next, o, h => (next (o h x)).answer o h

noncomputable def queries (P : Interaction H X) (o : Policy H X) (h : List H) : List X :=
  (P.train.probes o h).map Prod.snd

theorem queries_length (P : Interaction H X) (o : Policy H X) (h : List H) :
    (P.queries o h).length = (P.train.probes o h).length := by
  simp only [queries, List.length_map]

theorem replay (P : Interaction H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ p ∈ P.train.probes o h, o' p.1 p.2 = o p.1 p.2) :
    P.answer o' h = P.answer o h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih _ agree
  | read x next ih =>
    simp only [train, Train.probes, List.mem_cons] at agree
    have eq : o' h x = o h x := agree (h, x) (Or.inl rfl)
    simp only [answer, eq]
    exact ih (o h x) h (fun p hp => agree p (Or.inr hp))

theorem queries_replay (P : Interaction H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ p ∈ P.train.probes o h, o' p.1 p.2 = o p.1 p.2) :
    P.queries o' h = P.queries o h :=
  congrArg (List.map Prod.snd) (P.train.probes_replay o o' h agree)

theorem replay_segment (P : Interaction H X) (o o' : Policy H X) (h : List H)
    (agree : ∀ k, h <+: k → k <+: P.train.run o h → o' k = o k) :
    P.answer o' h = P.answer o h := by
  apply replay
  intro p hp
  obtain ⟨lo, hi⟩ := P.train.probes_between o h p hp
  exact congrFun (agree p.1 lo hi) p.2

/-- The prefix tables are independent of b. For all later reads it suffices
to keep the features visited on the original path, even for adaptive control. -/
theorem localReads {T : ℕ} (P : I → Interaction H X) (A : Policy H X) (l : ℕ)
    (bound : ∀ i b, ((P i).queries (tailPolicy A l b) []).length ≤ T) :
    LocalReads (fun i b => ((P i).answer (tailPolicy A l b) [] : ℝ)) T := by
  classical
  intro i b
  let q := (P i).queries (tailPolicy A l b) []
  refine ⟨q.toFinset, (List.toFinset_card_le q).trans (bound i b), ?_⟩
  intro b' agree
  apply congrArg Subtype.val
  apply replay
  intro p hp
  by_cases early : p.1.length < l
  · simp only [tailPolicy, if_pos early]
  · simp only [tailPolicy, if_neg early]
    apply agree
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)

end Interaction
end Langford
end

/- Part 39: PrivateCollision -/

/-!
At a collision the training output may supply private information to
the predictor. We compare only the very same label and policy. A strict
majority is needed in the second experiment for a positive weight.
-/
noncomputable section
namespace Langford

variable {X Y I : Type} [DecidableEq X]

/-- The use of the same label at training and prediction has probability
at least 2pᵢ − 1 under any coupling of the two marginal laws. -/
noncomputable def PrivateRisk (P : Y → Training X) (ans : Y → Policy (X × UnitVal) X → UnitVal)
    (C : ℝ) (r : UnitVal → UnitVal) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p → ∀ i,
        (2 * p i - 1) * ((ans (e i) o : ℝ) - p i)^2 ≤
          C * Record.binaryRisk a p (applyReply r b)

variable {P : Y → Training X} {ans : Y → Policy (X × UnitVal) X → UnitVal}
  {C : ℝ} {r : UnitVal → UnitVal}

theorem PrivateRisk.common_error (risk : PrivateRisk P ans C r) (hc : 0 ≤ C)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε)
    [Fintype I] (e : I → Y) (inj : Function.Injective e) (h : Record X) (hl : 0 < h.length)
    (same : ∀ i, (P (e i)).run Record.empirical [] = h)
    (p : I → ℝ) (hp : Interior p) (j : I) :
    (2 * p j - 1) * ((ans (e j) Record.empirical : ℝ) - p j)^2 ≤ C * ε^2 := by
  have bound := risk I e inj Record.empirical (fun _ => h) h.length (Record.empirical h)
    hl (fun i => ⟨same i, rfl, rfl⟩) p hp j
  exact bound.trans (mul_le_mul_of_nonneg_left (Record.rounded_empirical h hl p hp he) hc)

/-- The answer may depend on the complete training run. Both experiments
use the same training label and the same oracle when asking for that answer. -/
theorem PrivateRisk.empirical_injective (risk : PrivateRisk P ans C r) (hc : 0 ≤ C)
    (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ 1 / (16 * (1 + C)))
    (pos : ∀ y, 0 < ((P y).run Record.empirical []).length) :
    Function.Injective (fun y => (P y).run Record.empirical []) := by
  intro y z eq
  by_contra ne
  let h := (P y).run Record.empirical []
  let v : ℝ := ans y Record.empirical
  let ε := 1 / (16 * (1 + C))
  have small : 6 * C * ε^2 < 1/16 := by
    unfold ε
    rw [div_pow, one_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc, sq_nonneg C]
  have point : (2 * 1 - 1) * (v - 1)^2 ≤ C * ε^2 :=
    risk.common_error hc he (fun _ : Unit => y)
      (fun _ _ _ => Subsingleton.elim _ _) h (pos y) (fun _ => rfl)
      (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩ ()
  let e := fun i : Bool => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, (P (e i)).run Record.empirical [] = h := by
    intro i
    cases i
    · exact eq.symm
    · exact rfl
  let p : Bool → ℝ := fun i => if i then 3/4 else 1/4
  have hp : Interior p := by
    constructor
    · intro i
      cases i <;> norm_num [p]
    · norm_num [p]
  have majority : (2 * (3/4) - 1) * (v - 3/4)^2 ≤ C * ε^2 :=
    risk.common_error hc he e inj h (pos y) same p hp true
  linarith only [point, majority, small, sq_nonneg ((v - 1) + (v - 3/4))]

end Langford
end

/- Part 40: JointRun -/

/-!
A terminating operational run retaining its entire final configuration.
The return value can depend on anything kept in that configuration.
The depth cutoff imposes an unconditional bound on the unrolled tree,
including paths that no admissible oracle ever follows.
-/
noncomputable section
namespace Langford.Trainer

variable {Y H X S : Type}

/-- The last index records the configuration at the actual stop action.
The time index counts training updates and reads. -/
inductive JointRun (A : Trainer Y H X S) (o : Policy H X) :
    S → List H → ℕ → List H → List (List H × X) → S → Prop where
  | stop {s h} : A.step s = .stop → JointRun A o s h 0 h [] s
  | emit {s h a s' n out reads final} : A.step s = .emit a s' →
      JointRun A o s' (h ++ [a]) n out reads final →
      JointRun A o s h (n+1) out reads final
  | read {s h x k n out reads final} : A.step s = .read x k →
      JointRun A o (k (o h x)) h n out reads final →
      JointRun A o s h (n+1) out ((h,x) :: reads) final

variable {A : Trainer Y H X S} {o : Policy H X} {s final : S}
  {h out : List H} {n T : ℕ} {reads : List (List H × X)}

theorem JointRun.erase (run : A.JointRun o s h n out reads final) :
    A.Run o s h n out reads := by
  induction run with
  | stop eq => exact .stop eq
  | emit eq _ ih => exact .emit eq ih
  | read eq _ ih => exact .read eq ih

theorem Run.toJoint (run : A.Run o s h n out reads) :
    ∃ final, A.JointRun o s h n out reads final := by
  induction run with
  | stop eq => exact ⟨_, .stop eq⟩
  | emit eq _ ih =>
    obtain ⟨f, next⟩ := ih
    exact ⟨f, .emit eq next⟩
  | read eq _ ih =>
    obtain ⟨f, next⟩ := ih
    exact ⟨f, .read eq next⟩

theorem JointRun.account (run : A.JointRun o s h n out reads final) :
    out.length + reads.length = h.length + n :=
  run.erase.account

variable (A)

/-- An actual stop returns the result of the final state even if the last
oracle action has exhausted the fuel. Divergent paths are totalized. -/
noncomputable def jointUnroll (result : S → UnitVal) : ℕ → S → Interaction H X
  | 0, s => .stop (result s)
  | n+1, s => match A.step s with
    | .stop | .stuck => .stop (result s)
    | .emit a s' => .emit a (jointUnroll result n s')
    | .read x k => .read x (fun v => jointUnroll result n (k v))

noncomputable def jointTree (result : S → UnitVal) (T : ℕ) (y : Y) : Interaction H X :=
  A.jointUnroll result T (A.start y)

theorem jointUnroll_train (result : S → UnitVal) (T : ℕ) (s : S) :
    (A.jointUnroll result T s).train = A.unroll T s := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih =>
    cases eq : A.step s <;> simp only [jointUnroll, unroll, eq, Interaction.train, ih]

theorem jointTree_train (result : S → UnitVal) (T : ℕ) (y : Y) :
    (A.jointTree result T y).train = A.tree T y :=
  A.jointUnroll_train result T (A.start y)

/-- No termination hypothesis or admissibility restriction is used here. -/
theorem unroll_probes (T : ℕ) (s : S) (o : Policy H X) (h : List H) :
    ((A.unroll T s).probes o h).length ≤ T := by
  induction T generalizing s h with
  | zero => exact le_rfl
  | succ T ih =>
    cases eq : A.step s with
    | stop => simp only [unroll, eq, Train.probes, List.length_nil, Nat.zero_le]
    | stuck => simp only [unroll, eq, Train.probes, List.length_nil, Nat.zero_le]
    | emit a s' =>
      rw [unroll, eq]
      exact (ih s' (h ++ [a])).trans (Nat.le_succ _)
    | read x k =>
      rw [unroll, eq]
      exact Nat.succ_le_succ (ih (k (o h x)) h)

theorem jointTree_probes (result : S → UnitVal) (T : ℕ) (y : Y) (o : Policy H X) :
    ((A.jointTree result T y).train.probes o []).length ≤ T := by
  rw [jointTree_train]
  exact A.unroll_probes T (A.start y) o []

theorem jointTree_queries (result : S → UnitVal) (T : ℕ) (y : Y) (o : Policy H X) :
    ((A.jointTree result T y).queries o []).length ≤ T := by
  rw [Interaction.queries_length]
  exact A.jointTree_probes result T y o

variable {A}

theorem JointRun.answer (run : A.JointRun o s h n out reads final) (result : S → UnitVal)
    (bound : n ≤ T) :
    (A.jointUnroll result T s).answer o h = result final := by
  induction run generalizing T with
  | stop eq => cases T <;> simp only [jointUnroll, eq, Interaction.answer]
  | emit eq _ ih =>
    cases T with
    | zero => omega
    | succ T =>
      rw [jointUnroll, eq]
      exact ih (Nat.le_of_succ_le_succ bound)
  | read eq _ ih =>
    cases T with
    | zero => omega
    | succ T =>
      rw [jointUnroll, eq]
      exact ih (Nat.le_of_succ_le_succ bound)

theorem jointTree_correct {y : Y} (run : A.JointRun o (A.start y) [] n out reads final)
    (result : S → UnitVal) (bound : n ≤ T) :
    (A.jointTree result T y).train.run o [] = out ∧
    (A.jointTree result T y).train.probes o [] = reads ∧
    (A.jointTree result T y).answer o [] = result final := by
  rw [jointTree_train]
  obtain ⟨emitted, probed⟩ := tree_correct run.erase bound
  exact ⟨emitted, probed, run.answer result bound⟩

theorem jointTree_first {A : Trainer Y (X × UnitVal) X S} (result : S → UnitVal)
    (ht : 0 < T) (first : StartsByTraining A) :
    TrainsFirst (fun y => (A.jointTree result T y).train) := by
  intro y
  change ∃ a next, (A.jointTree result T y).train = Train.emit a next
  rw [jointTree_train]
  exact first_emit ht first y

end Langford.Trainer
end

/- Part 41: Coupling -/

/-!
The two labels used in training and prediction can have any joint law
whose two marginals are p. Only the loss when both labels equal the same
specified target is needed in the private-information argument.
-/
noncomputable section
open Finset
namespace Langford

variable {I : Type} [Fintype I]

structure Coupling (p : I → ℝ) (g : I → I → ℝ) : Prop where
  nonneg : ∀ y i, 0 ≤ g y i
  row : ∀ y, ∑ i, g y i = p y
  col : ∀ i, ∑ y, g y i = p i

namespace Coupling
variable {p : I → ℝ} {g : I → I → ℝ}

theorem product (hp : Interior p) : Coupling p (fun y i => p y * p i) where
  nonneg y i := mul_nonneg (hp.1 y).le (hp.1 i).le
  row y := by rw [← mul_sum, hp.2, mul_one]
  col i := by rw [← sum_mul, hp.2, one_mul]

theorem same_label [DecidableEq I] (hp : Interior p) :
    Coupling p (fun y i => if y = i then p i else 0) where
  nonneg y i := by
    split
    · exact (hp.1 i).le
    · exact le_rfl
  row y := by simp
  col i := by simp

/-- The two events of mass p u have union of mass at most one. -/
theorem diagonal_mass (hg : Coupling p g) (hp : Interior p) (u : I) :
    2 * p u - 1 ≤ g u u := by
  classical
  have per_row (y : I) :
      (if y = u then p u else 0) + g y u ≤ p y + (if y = u then g u u else 0) := by
    by_cases eq : y = u
    · subst y
      simp
    · simp only [if_neg eq, zero_add, add_zero]
      exact (single_le_sum (f := g y) (fun i _ => hg.nonneg y i) (mem_univ u)).trans_eq
        (hg.row y)
  have h := sum_le_sum (s := univ) (fun y _ => per_row y)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, hg.col, hp.2] at h
  linarith only [h]

theorem diagonal_cost (hg : Coupling p g) (hp : Interior p) (v : I → I → UnitVal) (u : I) :
    (2 * p u - 1) * ((v u u : ℝ) - p u)^2 ≤
      ∑ y, ∑ i, g y i * ((v y i : ℝ) - p i)^2 := by
  let cost := fun y i => g y i * ((v y i : ℝ) - p i)^2
  have hn (y i : I) : 0 ≤ cost y i := mul_nonneg (hg.nonneg y i) (sq_nonneg _)
  calc
    _ ≤ cost u u := mul_le_mul_of_nonneg_right (hg.diagonal_mass hp u) (sq_nonneg _)
    _ ≤ ∑ i, cost u i := single_le_sum (fun i _ => hn u i) (mem_univ u)
    _ ≤ ∑ y, ∑ i, cost y i :=
      single_le_sum (fun y _ => sum_nonneg (fun i _ => hn y i)) (mem_univ u)

end Coupling
end Langford
end

/- Part 42: InteractionMap -/

/-!
Mapping oracle replies inside a joint interaction has exactly the effect of
mapping the policy. It preserves the emitted records and every read key.
-/
noncomputable section
namespace Langford
variable {H X : Type}

namespace Interaction

noncomputable def mapReply (r : UnitVal → UnitVal) : Interaction H X → Interaction H X
  | .stop v => .stop v
  | .emit a next => .emit a (next.mapReply r)
  | .read x next => .read x (fun v => (next (r v)).mapReply r)

theorem train_mapReply (P : Interaction H X) (r : UnitVal → UnitVal) :
    (P.mapReply r).train = P.train.mapReply r := by
  induction P with
  | stop => rfl
  | emit a next ih => exact congrArg (Train.emit a) ih
  | read x next ih => exact congrArg (Train.read x) (funext (fun v => ih (r v)))

theorem answer_mapReply (P : Interaction H X) (r : UnitVal → UnitVal)
    (o : Policy H X) (h : List H) :
    (P.mapReply r).answer o h = P.answer (applyPolicy r o) h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih (h ++ [a])
  | read x next ih => exact ih (r (o h x)) h

theorem probes_mapReply (P : Interaction H X) (r : UnitVal → UnitVal)
    (o : Policy H X) (h : List H) :
    (P.mapReply r).train.probes o h = P.train.probes (applyPolicy r o) h := by
  induction P generalizing h with
  | stop => rfl
  | emit a next ih => exact ih (h ++ [a])
  | read x next ih => exact congrArg (List.cons (h, x)) (ih (r (o h x)) h)

theorem queries_mapReply (P : Interaction H X) (r : UnitVal → UnitVal)
    (o : Policy H X) (h : List H) :
    (P.mapReply r).queries o h = P.queries (applyPolicy r o) h := by
  rw [queries, queries, probes_mapReply]

end Interaction
end Langford
end

/- Part 43: PrivateScalar -/

/-!
A scalar terminal comparison with private information from training.
Move both candidate laws toward their differing coordinate. This keeps
their scalar means equal and gives a positive diagonal weight under
every coupling, even if the coupling depends on the law.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y I : Type} [DecidableEq X]

/-- The diagonal comparison with a single unconditional target mean. -/
noncomputable def PrivateScalarRisk (P : Y → Training X) (ans : Y → Policy (X × UnitVal) X → UnitVal)
    (C : ℝ) (r : UnitVal → UnitVal) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X),
      0 < l → (∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧ o (a i) = b) →
      ∀ p : I → ℝ, Interior p → ∀ i,
        (2 * p i - 1) * ((ans (e i) o : ℝ) - p i)^2 ≤
          C * Record.scalarRisk a p (applyReply r b)

variable {P : Y → Training X} {ans : Y → Policy (X × UnitVal) X → UnitVal}
  {C : ℝ} {r : UnitVal → UnitVal}

theorem PrivateScalarRisk.constant_error (risk : PrivateScalarRisk P ans C r) (hc : 0 ≤ C)
    [Fintype I] (e : I → Y) (inj : Function.Injective e)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (v : UnitVal)
    (hl : 0 < l) (same : ∀ i, (P (e i)).run o [] = a i ∧ (a i).length = l ∧
      o (a i) = fun _ => v)
    (p : I → ℝ) (hp : Interior p) (j : I) {ε : ℝ}
    (he : |(r v : ℝ) - Record.scalarMean a p| ≤ ε) :
    (2 * p j - 1) * ((ans (e j) o : ℝ) - p j)^2 ≤ C * ε^2 := by
  have bound := risk I e inj o a l (fun _ => v) hl same p hp j
  have eq : Record.scalarRisk a p (applyReply r (fun _ => v)) =
      ((r v : ℝ) - Record.scalarMean a p)^2 :=
    Record.scalarRisk_constant a (fun i => hl.trans_eq (same i).2.1.symm) hp (r v)
  rw [eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (he.trans (le_abs_self _))) hc)

theorem PrivateScalarRisk.common_error (risk : PrivateScalarRisk P ans C r) (hc : 0 ≤ C)
    {ε : ℝ} (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ ε)
    [Fintype I] (e : I → Y) (inj : Function.Injective e) (h : Record X) (hl : 0 < h.length)
    (same : ∀ i, (P (e i)).run Record.scalarPolicy [] = h)
    (p : I → ℝ) (hp : Interior p) (j : I) :
    (2 * p j - 1) * ((ans (e j) Record.scalarPolicy : ℝ) - p j)^2 ≤ C * ε^2 := by
  let v : UnitVal := ⟨Record.targetMean h, Record.targetMean_bounds h⟩
  apply risk.constant_error hc e inj Record.scalarPolicy (fun _ => h) h.length v hl
    (fun i => ⟨same i, rfl, rfl⟩) p hp j
  simp only [Record.scalarMean, ← sum_mul, hp.2, one_mul]
  exact he v

/-- The answer may depend on the complete training run. Both experiments
use the same training label and the same oracle when asking for that answer. -/
theorem PrivateScalarRisk.empirical_injective (risk : PrivateScalarRisk P ans C r) (hc : 0 ≤ C)
    (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ 1 / (16 * (1 + C)))
    (pos : ∀ y, 0 < ((P y).run Record.scalarPolicy []).length) :
    Function.Injective (fun y => (P y).run Record.scalarPolicy []) := by
  intro y z eq
  by_contra ne
  let h := (P y).run Record.scalarPolicy []
  let v : ℝ := ans y Record.scalarPolicy
  let ε := 1 / (16 * (1 + C))
  have small : 6 * C * ε^2 < 1/16 := by
    unfold ε
    rw [div_pow, one_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc, sq_nonneg C]
  have point : (2 * 1 - 1) * (v - 1)^2 ≤ C * ε^2 :=
    risk.common_error hc he (fun _ : Unit => y)
      (fun _ _ _ => Subsingleton.elim _ _) h (pos y) (fun _ => rfl)
      (fun _ => 1) ⟨fun _ => zero_lt_one, by simp⟩ ()
  let e := fun i : Bool => if i then y else z
  have inj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e, ne, Ne.symm ne]
  have same : ∀ i, (P (e i)).run Record.scalarPolicy [] = h := by
    intro i
    cases i
    · exact eq.symm
    · exact rfl
  let p : Bool → ℝ := fun i => if i then 3/4 else 1/4
  have hp : Interior p := by
    constructor
    · intro i
      cases i <;> norm_num [p]
    · norm_num [p]
  have majority : (2 * (3/4) - 1) * (v - 3/4)^2 ≤ C * ε^2 :=
    risk.common_error hc he e inj h (pos y) same p hp true
  linarith only [point, majority, small, sq_nonneg ((v - 1) + (v - 3/4))]

private noncomputable def majorityLaw (i : Fin 3) (p : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  (if j = i then 3/4 else 0) + (1/4) * p j

private theorem majorityLaw_pos (i : Fin 3) {p : Fin 3 → ℝ} (hp : Interior p) :
    Interior (majorityLaw i p) ∧ 3/4 ≤ majorityLaw i p i := by
  have pos (j : Fin 3) : 0 < (1/4) * p j := mul_pos (by norm_num) (hp.1 j)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    unfold majorityLaw
    exact add_pos_of_nonneg_of_pos (by split <;> norm_num) (pos j)
  · simp only [majorityLaw, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, hp.2]
    norm_num
  · simp only [majorityLaw, if_pos rfl]
    exact le_add_of_nonneg_right (pos i).le

omit [DecidableEq X] in
private theorem majorityLaw_mean (i : Fin 3) (a : Fin 3 → Record X) {p q : Fin 3 → ℝ}
    (eq : Record.scalarMean a p = Record.scalarMean a q) :
    Record.scalarMean a (majorityLaw i p) = Record.scalarMean a (majorityLaw i q) := by
  simp only [Record.scalarMean, majorityLaw, add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at eq ⊢
  rw [eq]

private theorem majority_weight {p v ε : ℝ} (hp : 3/4 ≤ p)
    (h : (2 * p - 1) * (v - p)^2 ≤ C * ε^2) :
    p * (v - p)^2 ≤ 2 * C * ε^2 := by
  calc
    _ ≤ 2 * (2 * p - 1) * (v - p)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)
    _ = 2 * ((2 * p - 1) * (v - p)^2) := mul_assoc _ _ _
    _ ≤ 2 * (C * ε^2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

/-- The answer can depend on the entire policy and the label. Only a
positive length bound on emitted records is needed. -/
theorem private_scalar_impossible [Fintype Y] {T : ℕ} (hc : 0 ≤ C)
    (hbig : 2 * T^2 < Fintype.card Y)
    (he : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ 1 / (16 * (1 + C)))
    (fixes : ∀ a, Dyadic a → r a = a)
    (len : ∀ y o, 0 < ((P y).run o []).length ∧ ((P y).run o []).length ≤ T) :
    ¬ PrivateScalarRisk P ans C r := by
  intro risk
  obtain ⟨s, g, l, size, hl, realize⟩ :=
    select_paths (fun y o => (P y).run o []) len (Train.causal P) Record.scalarPolicy
      (risk.empirical_injective hc he (fun y => (len y _).1))
  have h3 : Fintype.card (Fin 3) ≤ s.card := by
    rw [Fintype.card_fin]
    by_contra h
    have hs : s.card ≤ 2 := by omega
    rw [mul_comm] at hbig
    exact (not_le.mpr hbig) (size.trans (Nat.mul_le_mul_left _ hs))
  obtain ⟨e, inside⟩ := Function.Embedding.exists_of_card_le_finset h3
  have mem (i : Fin 3) : e i ∈ s := inside ⟨i,rfl⟩
  let a : Fin 3 → Record X := fun i => g (e i)
  apply scalar_collision (fun i => Record.targetMean (a i)) (fun _ => Record.targetMean_bounds _)
  intro p q hp hq eq
  change Record.scalarMean a p = Record.scalarMean a q at eq
  funext i
  by_contra hne
  obtain ⟨hp', heavy_p⟩ := majorityLaw_pos i hp
  obtain ⟨hq', heavy_q⟩ := majorityLaw_pos i hq
  have diff : majorityLaw i p i ≠ majorityLaw i q i := by
    intro h
    apply hne
    unfold majorityLaw at h
    linarith only [h]
  have eq' := majorityLaw_mean i a eq
  obtain ⟨η, hη, gap⟩ := coordinate_gap (hp'.1 i) (hq'.1 i) (show 0 ≤ 2*C by positivity) diff
  obtain ⟨round, legal, _, err⟩ := dense_dyadic.2 η hη
  let μ : UnitVal := ⟨Record.scalarMean a (majorityLaw i p), Record.scalarMean_bounds a hp'⟩
  let v := round μ
  have hpv : |(r v : ℝ) - Record.scalarMean a (majorityLaw i p)| ≤ η := by
    rw [fixes v (legal μ)]
    exact err μ
  have hqv : |(r v : ℝ) - Record.scalarMean a (majorityLaw i q)| ≤ η := eq' ▸ hpv
  obtain ⟨o, ho⟩ := realize (fun _ => v)
  have same (j : Fin 3) : (P (e j)).run o [] = a j ∧
      (a j).length = l ∧ o (a j) = fun _ => v :=
    ⟨(ho _ (mem j)).1, hl _ (mem j), (ho _ (mem j)).2⟩
  have pos : 0 < l := by
    rw [← (same 0).2.1, ← (same 0).1]
    exact (len _ _).1
  exact gap _
    (majority_weight heavy_p (risk.constant_error hc e e.injective o a l v pos same _ hp' i hpv))
    (majority_weight heavy_q (risk.constant_error hc e e.injective o a l v pos same _ hq' i hqv))

end Langford
end

/- Part 44: JointReplay -/

/-!
Simulation preserving the answer of the entire interaction. The routine may
pass all its private state from training to prediction. A single machine
simulates the full collection of paths and the actual replies at all probes.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y I : Type}

private theorem clip_table_dyadic (V : Finset X) {b : Table X} (legal : ∀ x, Dyadic (b x)) :
    ∀ x, Dyadic (clipTable V b x) := by
  classical
  intro x
  by_cases h : x ∈ V
  · rw [clipTable_eq V b h]
    exact legal x
  · simp only [clipTable, if_neg h]
    exact dense_dyadic.1

private theorem clip_policy_dyadic (U : Finset (Record X)) (V : Finset X)
    {o : Policy (X × UnitVal) X} (legal : ∀ h x, Dyadic (o h x)) :
    ∀ h x, Dyadic (clipPolicy U V o h x) := by
  classical
  intro h x
  by_cases p : h ∈ U
  · rw [clipPolicy_eq U V o p]
    exact clip_table_dyadic V (legal h) x
  · simp only [clipPolicy, if_neg p]
    exact dense_dyadic.1

abbrev Joint (X : Type) := Interaction (X × UnitVal) X

variable {P : Y → Joint X} {cyclic : Bool}

private theorem probe_position (first : cyclic = true → TrainsFirst (fun y => (P y).train))
    (y : Y) (o : Policy (X × UnitVal) X) (p : Record X × X)
    (hp : p ∈ (P y).train.probes o []) : cyclic = false ∨ 0 < p.1.length := by
  rcases (show cyclic = false ∨ cyclic = true by cases cyclic <;> simp) with hc | hc
  · exact Or.inl hc
  obtain ⟨a, next, h⟩ := first hc y
  change (P y).train = Train.emit a next at h
  rw [h, Train.probes] at hp
  exact Or.inr (lt_of_lt_of_le (by simp) (next.probes_between o ([] ++ [a]) p hp).1.length_le)

variable [DecidableEq X]

/-- Preserve the complete answer, allowing a different private state for
each supported label even when the emitted records coincide. -/
theorem joint_replay [Fintype I] (e : I → Y)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X)
    (legal : ∀ h x, Dyadic (o h x)) (legalB : ∀ x, Dyadic (b x)) (hl : 0 < l)
    (ends : ∀ i, (P (e i)).train.run o [] = a i ∧ (a i).length = l ∧ o (a i) = b)
    (first : cyclic = true → TrainsFirst (fun y => (P y).train)) :
    ∃ (S : Type) (g : GridOracle X S) (s : S),
      (cyclic = true → s = g.start) ∧
      (∀ x ∈ Record.unionRows a, g.read s x = b x) ∧
      ∀ i, (P (e i)).train.run g.policy [] = a i ∧ (a i).length = l ∧
        g.after (a i) = s ∧ g.tieFree (a i) ∧
        (P (e i)).answer g.policy [] = (P (e i)).answer o [] := by
  classical
  let K := univ.biUnion (fun i => ((P (e i)).train.probes o []).toFinset)
  let U := K.image Prod.fst
  let V := Record.unionRows a ∪ K.image Prod.snd
  let c := clipPolicy U V o
  let d := clipTable V b
  obtain ⟨m, s, reply, reset, values, track⟩ :=
    machine_on_paths a l hl c (clipPolicy_finite U V o) d (clipTable_finite V b) cyclic
  have ok (q : m.State) (x : X) : Dyadic (m.read q x) := by
    rcases values q x with eq | ⟨h, eq⟩
    · rw [eq]
      exact clip_table_dyadic V legalB x
    · rw [eq]
      exact clip_policy_dyadic U V legal h x
  let H := univ.biUnion (fun i => (a i).toFinset)
  have mem (i : I) (z : X × UnitVal) (hz : z ∈ a i) : z ∈ H :=
    mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hz⟩
  obtain ⟨g, start, read, steps, strict⟩ := grid_on_symbols m ok H
  have state (i : I) (h : Record X) (ph : h <+: a i) : g.after h = m.after h := by
    rw [GridOracle.after, StateOracle.after, start]
    exact fold_agrees _ _ _ _ (fun q z hz => steps q z (mem i z (ph.mem hz)))
  have done (i : I) : g.after (a i) = s :=
    (state i _ (List.prefix_refl _)).trans
      ((track i _ (List.prefix_refl _)).2 (ends i).2.1)
  have final : g.read s = d := by rw [read, reply]
  refine ⟨m.State, g, s, fun h => (reset h).trans start.symm, ?_, ?_⟩
  · intro x hx
    rw [final]
    exact clipTable_eq V b (mem_union.mpr (Or.inl hx))
  intro i
  obtain ⟨run, len, hb⟩ := ends i
  have agree (p : Record X × X) (hp : p ∈ (P (e i)).train.probes o []) :
      g.policy p.1 p.2 = o p.1 p.2 := by
    have key : p ∈ K := mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hp⟩
    have stored : p.2 ∈ V := mem_union.mpr (Or.inr (mem_image_of_mem _ key))
    have ph := ((P (e i)).train.probes_between o [] p hp).2
    rw [run] at ph
    rcases ph.length_le.lt_or_eq with lt | eq
    · have okpos := probe_position first (e i) o p hp
      have same := (track i p.1 ph).1 okpos (lt.trans_eq len)
      rw [GridOracle.policy, state i p.1 ph, read]
      change m.policy p.1 p.2 = _
      rw [same]
      exact (congrFun (clipPolicy_eq U V o (mem_image_of_mem Prod.fst key)) p.2).trans
        (clipTable_eq V _ stored)
    · rw [ph.eq_of_length eq, GridOracle.policy, done i, final, hb]
      exact clipTable_eq V _ stored
  exact ⟨((P (e i)).train.replay o g.policy [] agree).trans run, len, done i,
    fun z hz => strict z (mem i z hz), (P (e i)).replay o g.policy [] agree⟩

end Langford
end

/- Part 45: JointLoss -/

/-!
Loss comparison for one invocation with arbitrary private information.
Only the answer on the matching training and prediction label is fixed
by the operational run. Even the other answers and the coupling may be
chosen after the distribution is known.
-/
noncomputable section
open Finset
namespace Langford
variable {X Y S : Type} [DecidableEq X]

noncomputable def jointCost {I : Type} [Fintype I] (scalar : Bool)
    (a : I → Record X) (p : I → ℝ) (b : Table X) : ℝ :=
  if scalar then Record.scalarRisk a p b else Record.binaryRisk a p b

theorem jointCost_congr {I : Type} [Fintype I] (scalar : Bool)
    (a : I → Record X) (p : I → ℝ) (b b' : Table X)
    (same : ∀ x ∈ Record.unionRows a, b x = b' x) :
    jointCost scalar a p b = jointCost scalar a p b' := by
  by_cases hs : scalar = true
  · simp only [jointCost, if_pos hs]
    apply sum_congr rfl
    intro x hx
    rw [same x hx]
  · simp only [jointCost, if_neg hs]
    apply sum_congr rfl
    intro x hx
    rw [same x hx]

noncomputable def JointGuarantee (scalar cyclic : Bool) (A : Trainer Y (X × UnitVal) X S)
    (result : S → UnitVal) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V) (v : I → UnitVal),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
        ∃ n r final, A.JointRun m.policy (A.start (e i)) [] n (out i) r final ∧
          result final = v i) →
      ∀ p : I → ℝ, Interior p →
        ∃ (γ : I → I → ℝ) (w : I → I → UnitVal),
          Coupling p γ ∧ (∀ i, w i i = v i) ∧
          ∑ y, ∑ i, γ y i * ((w y i : ℝ) - p i)^2 ≤
            C * jointCost scalar out p (m.read s)

variable {scalar cyclic : Bool} {A : Trainer Y (X × UnitVal) X S}
  {result : S → UnitVal} {C : ℝ}

theorem JointGuarantee.diagonal (risk : JointGuarantee scalar cyclic A result C)
    (I : Type) [Fintype I] (e : I → Y) (he : Function.Injective e)
    (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V) (v : I → UnitVal)
    (reset : cyclic = true → s = m.start) (hl : 0 < l)
    (ends : ∀ i, (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
      ∃ n r final, A.JointRun m.policy (A.start (e i)) [] n (out i) r final ∧
        result final = v i)
    (p : I → ℝ) (hp : Interior p) (i : I) :
    (2 * p i - 1) * ((v i : ℝ) - p i)^2 ≤ C * jointCost scalar out p (m.read s) := by
  obtain ⟨γ, w, hg, hw, bound⟩ := risk I e he V m out l s v reset hl ends p hp
  have cost := (hg.diagonal_cost hp w i).trans bound
  rw [hw i] at cost
  exact cost

end Langford
end

/- Part 46: JointBound -/

/-!
One joint run includes all actions of the training procedure and a
prediction on the same label. The final state may retain every detail of
the interaction. The loss is allowed to use an arbitrary coupling.
-/
noncomputable section
open Finset
namespace Langford
variable {X Y S : Type} [DecidableEq X]
variable {scalar cyclic : Bool} {A : Trainer Y (X × UnitVal) X S}
  {result : S → UnitVal} {C : ℝ} {T L : ℕ} {r : UnitVal → UnitVal}

/-- Lift one finite family of histories and answers to actual executions
of a single machine. The predictor can see the complete training state. -/
theorem JointGuarantee.mapped (risk : JointGuarantee scalar cyclic A result C)
    (hT : 1 ≤ T) (len : BoundedTraining A T)
    (first : cyclic = true → StartsByTraining A) (hr : ∀ a, Dyadic (r a))
    (I : Type) [Fintype I] (e : I → Y) (he : Function.Injective e)
    (o : Policy (X × UnitVal) X) (a : I → Record X) (l : ℕ) (b : Table X)
    (hl : 0 < l) (ends : ∀ i, ((A.tree T (e i)).mapReply r).run o [] = a i ∧
      (a i).length = l ∧ o (a i) = b)
    (p : I → ℝ) (hp : Interior p) (i : I) :
    (2*p i-1) * (((A.jointTree result T (e i)).answer (applyPolicy r o) [] : ℝ) - p i)^2 ≤
      C * jointCost scalar a p (applyReply r b) := by
  have same (j : I) :
      (A.jointTree result T (e j)).train.run (applyPolicy r o) [] = a j ∧
        (a j).length = l ∧ applyPolicy r o (a j) = applyReply r b := by
    rw [Trainer.jointTree_train, ← Train.run_mapReply]
    exact ⟨(ends j).1, (ends j).2.1, congrArg (applyReply r) (ends j).2.2⟩
  obtain ⟨V, g, s, reset, rows, replay⟩ :=
    joint_replay (P := A.jointTree result T) (cyclic := cyclic) e (applyPolicy r o) a l
      (applyReply r b) (fun _ _ => hr _) (fun _ => hr _) hl same
      (fun h => Trainer.jointTree_first result hT (first h))
  rw [← jointCost_congr scalar a p (g.read s) (applyReply r b) rows]
  let v := fun j => (A.jointTree result T (e j)).answer (applyPolicy r o) []
  refine risk.diagonal I e he V g a l s v reset hl ?_ p hp i
  intro j
  obtain ⟨run, size, state, strict, eq⟩ := replay j
  obtain ⟨n, w, q, train, _, cap⟩ := len (e j) V g
  obtain ⟨f, jf⟩ := train.toJoint
  obtain ⟨hout, _, ans⟩ := Trainer.jointTree_correct jf result cap
  refine ⟨size, state, strict, n, q, f, ?_, ans.symm.trans eq⟩
  rw [← run, hout]
  exact jf

variable {P : Y → Joint X}

/-- The two restrictions to a single length work for the full interaction.
The decoder on retained records uses the fixed early policy and the
variable terminal table, and may depend on every reply along this path. -/
theorem private_extract [Fintype Y] (hc : 0 ≤ C)
    (rate : ∀ a, |(r a : ℝ) - (a : ℝ)| ≤ 1 / (16 * (1+C)))
    (fixes : ∀ a, Dyadic a → r a = a)
    (len : ∀ y o, 0 < ((P y).train.run o []).length ∧ ((P y).train.run o []).length ≤ T)
    (reads : ∀ y o, ((P y).queries o []).length ≤ T)
    (risk : PrivateRisk (fun y => (P y).train) (fun y o => (P y).answer o []) C r) :
    ∃ (s : Finset Y) (t : Finset X) (M : Channel s t) (f : s → Table t → ℝ),
      Fintype.card Y ≤ T^2 * s.card ∧ Degree M T ∧ ReadsOn Dyadic f T ∧ DiagonalOn Dyadic M f C := by
  obtain ⟨s, g, l, A, size, hl, realize⟩ :=
    select_paths_switch (fun y o => (P y).train.run o []) len
      (Train.causal (fun y => (P y).train)) Record.empirical
      (risk.empirical_injective hc rate (fun y => (len y _).1))
  let a : s → Record X := fun i => g i.val
  have limits (i : s) : 0 < (a i).length ∧ (a i).length ≤ T := by
    let b : Table X := fun _ => ⟨0, le_rfl, zero_le_one⟩
    change 0 < (g i.val).length ∧ (g i.val).length ≤ T
    rw [← realize b i.val i.property]
    exact len _ _
  let t := Record.unionRows a
  let hp := fun i => (limits i).1
  let f := fun (i : s) (b : Table X) => ((P i.val).answer (tailPolicy A l b) [] : ℝ)
  refine ⟨s, t, Record.channel a hp, fun i b => f i (Record.extend t b), size,
    Record.channel_degree a hp (fun i => (limits i).2), ?_, ?_⟩
  · have hf : LocalReads f T :=
      Interaction.localReads (fun i : s => P i.val) A l (fun i b => reads i.val _)
    intro u b _
    obtain ⟨Q, small, replay⟩ := Record.extend_reads f hf t u b
    exact ⟨Q, small, fun b' _ => replay b'⟩
  · intro p hpos b hb i
    have pos : 0 < l := (hp i).trans_eq (hl i.val i.property)
    let d := Record.extend t b
    have common (j : s) : (P j.val).train.run (tailPolicy A l d) [] = a j ∧
         (a j).length = l ∧ tailPolicy A l d (a j) = d :=
      ⟨realize d j.val j.property, hl j.val j.property, tailPolicy_at A l d (hl j.val j.property)⟩
    have h := risk s Subtype.val Subtype.val_injective (tailPolicy A l d) a l d pos common p hpos i
    unfold d at h
    rw [applyReply_extend dense_dyadic fixes t b hb, Record.channel_risk a hp p b] at h
    exact h

end Langford
end

/- Part 47: Repeat -/

/-!
Repeated invocations with one persistent grid oracle. Each trainer starts
from its own input, but the oracle receives only the emitted records. Its
history is never truncated. Every read key below includes the entire
preceding history, even when that history spans several invocations.
-/
noncomputable section
namespace Langford
variable {Y X S V I : Type} {m : GridOracle X V}

theorem GridOracle.tieFree_append {h k : Record X}
    (hh : m.tieFree h) (hk : m.tieFree k) : m.tieFree (h ++ k) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hh a) (hk a)

variable [DecidableEq X]

namespace Trainer
variable {A : Trainer Y (X × UnitVal) X S}

/-- The same operational run after a returned prefix, with unchanged action
count and final private configuration. Only the recorded read keys shift. -/
theorem JointRun.after_return {s f : S} {k out : Record X} {n : ℕ}
    {r : List (Record X × X)} (run : A.JointRun m.policy s k n out r f)
    {h : Record X} (ret : m.after h = m.start) :
    A.JointRun m.policy s (h ++ k) n (h ++ out)
      (r.map (fun p => (h ++ p.1, p.2))) f := by
  have same (u : Record X) : m.policy (h ++ u) = m.policy u :=
    congrArg m.read (m.after_return ret u)
  induction run with
  | stop eq => exact .stop eq
  | emit eq _ ih =>
    apply JointRun.emit eq
    rw [List.append_assoc]
    exact ih
  | read eq _ ih =>
    rw [List.map_cons]
    apply JointRun.read eq
    rw [same]
    exact ih

/-- Successive runs on the labels indexed by a list. The state and the
comparison condition are checked at every boundary, including the last. -/
noncomputable def Repeated (A : Trainer Y (X × UnitVal) X S) (m : GridOracle X V)
    (e : I → Y) (n : I → ℕ) (out : I → Record X)
    (r : I → List (Record X × X)) (f : I → S) : Record X → List I → Prop
  | h, [] => m.after h = m.start ∧ m.tieFree h
  | h, i :: is => m.after h = m.start ∧ m.tieFree h ∧
      A.JointRun m.policy (A.start (e i)) h (n i) (h ++ out i)
        ((r i).map (fun p => (h ++ p.1, p.2))) (f i) ∧
      Repeated A m e n out r f (h ++ out i) is

theorem repeat_runs {e : I → Y} {n : I → ℕ} {out : I → Record X}
    {r : I → List (Record X × X)} {f : I → S}
    (runs : ∀ i, A.JointRun m.policy (A.start (e i)) [] (n i) (out i) (r i) (f i))
    (ret : ∀ i, m.after (out i) = m.start) (free : ∀ i, m.tieFree (out i))
    (xs : List I) : A.Repeated m e n out r f [] xs := by
  suffices aux : ∀ h, m.after h = m.start → m.tieFree h → A.Repeated m e n out r f h xs by
    exact aux [] rfl (by simp [GridOracle.tieFree])
  induction xs with
  | nil =>
    intro h hr hf
    rw [Repeated]
    exact ⟨hr, hf⟩
  | cons i xs ih =>
    intro h hr hf
    rw [Repeated]
    refine ⟨hr, hf, ?_, ih _ ((m.after_return hr (out i)).trans (ret i))
      (GridOracle.tieFree_append hf (free i))⟩
    simpa only [List.append_nil] using (runs i).after_return hr

end Trainer

/-- Equal block lengths give the exact number of emitted records for
uniform sampling from the concatenation, including repeated labels. -/
theorem GridOracle.repeated_records {out : I → Record X} {l : ℕ}
    (ret : ∀ i, m.after (out i) = m.start) (free : ∀ i, m.tieFree (out i))
    (len : ∀ i, (out i).length = l) (xs : List I) :
    m.after (xs.flatMap out) = m.start ∧ m.tieFree (xs.flatMap out) ∧
      (xs.flatMap out).length = xs.length * l := by
  induction xs with
  | nil => exact ⟨rfl, by simp [GridOracle.tieFree], by simp⟩
  | cons i xs ih =>
    rw [List.flatMap_cons]
    refine ⟨(m.after_return (ret i) _).trans ih.1, GridOracle.tieFree_append (free i) ih.2.1, ?_⟩
    rw [List.length_append, len i, ih.2.2, List.length_cons, Nat.succ_mul, add_comm]

end Langford
end

/- Part 48: Compose -/

/-!
Compose a trainer with a predictor on the same label. The predictor sees
the trainer's entire final configuration and may keep it in its own state.
The transfer between routines costs no oracle action. Predictions make
only reads, so the emitted records and the oracle's terminal state persist.
-/
noncomputable section
namespace Langford
variable {Y H X S U : Type}

namespace Trainer

/-- Compare the two finite executions with their own common fuel bound.
An indicator of either final configuration distinguishes unequal states. -/
theorem JointRun.unique {A : Trainer Y H X S} {o : Policy H X} {s f f' : S}
    {h out out' : List H} {n n' : ℕ} {r r' : List (List H × X)}
    (run : A.JointRun o s h n out r f) (run' : A.JointRun o s h n' out' r' f') :
    out = out' ∧ f = f' := by
  classical
  have hn : n ≤ max n n' := le_max_left _ _
  have hn' : n' ≤ max n n' := le_max_right _ _
  refine ⟨(run.erase.unroll_correct hn).1.symm.trans (run'.erase.unroll_correct hn').1, ?_⟩
  by_contra ne
  let sep : S → UnitVal := fun q =>
    if q = f then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩
  have eq : sep f = sep f' := (run.answer sep hn).symm.trans (run'.answer sep hn')
  have h₀ : (sep f : ℝ) = 0 := by simp [sep]
  have h₁ : (sep f' : ℝ) = 1 := by simp [sep, Ne.symm ne]
  exact zero_ne_one (h₀.symm.trans ((congrArg Subtype.val eq).trans h₁))

private noncomputable def predictorState (B : Predictor (S × Y) X U) : Sum (Y × S) U → U
  | .inl (y, s) => B.start (s, y)
  | .inr u => u

private noncomputable def predictorStep (B : Predictor (S × Y) X U) (u : U) :
    TrainAction H X (Sum (Y × S) U) :=
  match B.step u with
  | .stop _ => .stop
  | .read x k => .read x (fun v => .inr (k v))
  | .stuck => .stuck

private noncomputable def composeStep (A : Trainer Y H X S) (B : Predictor (S × Y) X U) :
    Sum (Y × S) U → TrainAction H X (Sum (Y × S) U)
  | .inr u => predictorStep B u
  | .inl (y, s) =>
    match A.step s with
    | .stop => predictorStep B (B.start (s, y))
    | .emit a s' => .emit a (.inl (y, s'))
    | .read x k => .read x (fun v => .inl (y, k v))
    | .stuck => .stuck

/-- The first state component retains the requested label through training.
The second carries predictor configurations after the first predictor read. -/
noncomputable def compose (A : Trainer Y H X S) (B : Predictor (S × Y) X U) :
    Trainer Y H X (Sum (Y × S) U) where
  start y := .inl (y, A.start y)
  step := composeStep A B

/-- If the predictor returns immediately, the final state is still on the
training side of the sum. Both cases use the actual predictor stop value. -/
noncomputable def composedResult (B : Predictor (S × Y) X U) (z : Sum (Y × S) U) : UnitVal :=
  match B.step (predictorState B z) with
  | .stop v => v
  | _ => ⟨0, le_rfl, zero_le_one⟩

private theorem follow_predictor (A : Trainer Y H X S) (B : Predictor (S × Y) X U)
    (o : Policy H X) (h : List H) {u : U} {v : UnitVal} {q : List X}
    (test : B.Run (o h) u v q) :
    ∀ z, predictorState B z = u → (A.compose B).step z = predictorStep B u →
      ∃ f, (A.compose B).JointRun o z h q.length h (q.map (fun x => (h, x))) f ∧
        composedResult B f = v := by
  induction test with
  | stop eq =>
    intro z hu hs
    refine ⟨z, .stop ?_, ?_⟩
    · rw [hs, predictorStep, eq]
    · rw [composedResult, hu, eq]
  | @read u x k v q eq _ ih =>
    intro z _ hs
    obtain ⟨f, run, hv⟩ := ih (.inr (k (o h x))) rfl rfl
    rw [predictorStep, eq] at hs
    exact ⟨f, .read hs run, hv⟩

private theorem compose_from {A : Trainer Y H X S} {o : Policy H X}
    (B : Predictor (S × Y) X U) (y : Y) {s f : S} {h out : List H}
    {n : ℕ} {r : List (List H × X)} (run : A.JointRun o s h n out r f) :
    ∀ {v q}, B.Run (o out) (B.start (f, y)) v q →
      ∃ z, (A.compose B).JointRun o (.inl (y, s)) h (q.length + n) out
        (r ++ q.map (fun x => (out, x))) z ∧ composedResult B z = v := by
  induction run with
  | @stop s h eq =>
    intro v q test
    exact follow_predictor A B o h test (.inl (y, s)) rfl (by simp only [compose, composeStep, eq])
  | @emit s h a s' n out reads final eq _ ih =>
    intro v q test
    obtain ⟨z, tail, hz⟩ := ih test
    have step : (A.compose B).step (.inl (y, s)) = .emit a (.inl (y, s')) := by
      simp only [compose, composeStep, eq]
    exact ⟨z, .emit step tail, hz⟩
  | @read s h x k n out reads final eq _ ih =>
    intro v q test
    obtain ⟨z, tail, hz⟩ := ih test
    have step : (A.compose B).step (.inl (y, s)) = .read x (fun v => .inl (y, k v)) := by
      simp only [compose, composeStep, eq]
    exact ⟨z, .read step tail, hz⟩

/-- The exact cost is the sum of the two action counts. All predictor
queries are logged at the final training history. -/
theorem JointRun.compose {A : Trainer Y H X S} {B : Predictor (S × Y) X U}
    {o : Policy H X} {y : Y} {f : S} {out : List H} {n : ℕ}
    {r : List (List H × X)} {v : UnitVal} {q : List X}
    (run : A.JointRun o (A.start y) [] n out r f)
    (test : B.Run (o out) (B.start (f, y)) v q) :
    ∃ z, (A.compose B).JointRun o ((A.compose B).start y) [] (n + q.length)
      out (r ++ q.map (fun x => (out, x))) z ∧ composedResult B z = v := by
  rw [Nat.add_comm n q.length]
  exact compose_from B y run test

end Trainer

variable {A : Trainer Y (X × UnitVal) X S} {B : Predictor (S × Y) X U}
  {T R : ℕ}

theorem StartsByTraining.compose (first : StartsByTraining A) (B : Predictor (S × Y) X U) :
    StartsByTraining (A.compose B) := by
  intro y
  obtain ⟨a, s, hs⟩ := first y
  exact ⟨a, .inl (y, s), by simp only [Trainer.compose, Trainer.composeStep, hs]⟩

theorem BoundedTraining.compose [DecidableEq X] (train : BoundedTraining A T)
    (pred : BoundedPrediction B R) : BoundedTraining (A.compose B) (T + R) := by
  intro y V m
  obtain ⟨n, out, r, actual, pos, cap⟩ := train y V m
  obtain ⟨f, run⟩ := actual.toJoint
  obtain ⟨v, q, test, qcap⟩ :=
    pred (f, y) (m.policy out) (m.small (m.after out)) (m.legal (m.after out))
  obtain ⟨z, joint, _⟩ := run.compose test
  exact ⟨_, _, _, joint.erase, pos, Nat.add_le_add cap qcap⟩

end Langford
end

/- Part 49: TwoStage -/

/-!
Two fresh routines may share the entire training configuration. Prediction
is required to terminate only at a reachable pair of private state and
oracle table. All requested labels use the same final training state in
their row of the prediction matrix.
-/
noncomputable section
namespace Langford
variable {X Y S U : Type} [DecidableEq X]

noncomputable def AfterTraining (A : Trainer Y (X × UnitVal) X S) (B : Predictor (S × Y) X U)
    (R : ℕ) : Prop :=
  ∀ y (V : Type) (m : GridOracle X V) n out r f,
    A.JointRun m.policy (A.start y) [] n out r f →
      ∀ u : Y, ∃ v q, B.Run (m.policy out) (B.start (f, u)) v q ∧ q.length ≤ R

/-- The predictor is tested on every training and target pair. The
coupling is allowed to depend on the experiment and on its label law. -/
noncomputable def SharedGuarantee (scalar cyclic : Bool) (A : Trainer Y (X × UnitVal) X S)
    (B : Predictor (S × Y) X U) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (e : I → Y), Function.Injective e →
    ∀ (V : Type) (m : GridOracle X V) (out : I → Record X) (l : ℕ) (s : V)
      (f : I → S) (w : I → I → UnitVal),
      (cyclic = true → s = m.start) → 0 < l →
      (∀ i, (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
        (∃ n r, A.JointRun m.policy (A.start (e i)) [] n (out i) r (f i)) ∧
        ∀ j, ∃ q, B.Run (m.read s) (B.start (f i, e j)) (w i j) q) →
      ∀ p : I → ℝ, Interior p →
        ∃ γ : I → I → ℝ, Coupling p γ ∧
          ∑ y, ∑ i, γ y i * ((w y i : ℝ) - p i)^2 ≤
            C * jointCost scalar out p (m.read s)

variable {A : Trainer Y (X × UnitVal) X S} {B : Predictor (S × Y) X U}
  {T R : ℕ} {scalar cyclic : Bool} {C : ℝ}

theorem BoundedPrediction.afterTraining (pr : BoundedPrediction B R)
    (A : Trainer Y (X × UnitVal) X S) : AfterTraining A B R := by
  intro _ _ m _ out _ f _ u
  exact pr (f, u) (m.policy out) (m.small (m.after out)) (m.legal (m.after out))

theorem AfterTraining.compose (pr : AfterTraining A B R) (tr : BoundedTraining A T) :
    BoundedTraining (A.compose B) (T + R) := by
  intro y V m
  obtain ⟨n, out, r, actual, pos, cap⟩ := tr y V m
  obtain ⟨f, run⟩ := actual.toJoint
  obtain ⟨v, q, test, qcap⟩ := pr y V m n out r f run y
  obtain ⟨z, joint, _⟩ := run.compose test
  exact ⟨_, _, _, joint.erase, pos, Nat.add_le_add cap qcap⟩

/-- Reconstruct the full matrix of actual test answers. Uniqueness of a
terminating joint execution identifies the diagonal with the given values
even when those executions were supplied without a time bound. -/
theorem SharedGuarantee.joint (risk : SharedGuarantee scalar cyclic A B C)
    (tr : BoundedTraining A T) (pr : AfterTraining A B R) :
    JointGuarantee scalar cyclic (A.compose B) (Trainer.composedResult B) C := by
  intro I _ e he V m out l s v reset hl ends p hp
  have train (i : I) : ∃ a f n r,
      A.JointRun m.policy (A.start (e i)) [] n a r f := by
    obtain ⟨n, a, r, run, _, _⟩ := tr (e i) V m
    obtain ⟨f, actual⟩ := run.toJoint
    exact ⟨a, f, n, r, actual⟩
  choose a f n r runs using train
  have predict (i j : I) : ∃ w q, B.Run (m.policy (a i)) (B.start (f i, e j)) w q := by
    obtain ⟨w, q, test, _⟩ := pr (e i) V m (n i) (a i) (r i) (f i) (runs i) (e j)
    exact ⟨w, q, test⟩
  choose w q tests using predict
  have matched (i : I) : a i = out i ∧ w i i = v i := by
    obtain ⟨z, joint, value⟩ := (runs i).compose (tests i i)
    obtain ⟨_, _, _, given, answer⟩ := (ends i).2.2.2
    obtain ⟨records, same⟩ := joint.unique given
    exact ⟨records, value.symm.trans ((congrArg (Trainer.composedResult B) same).trans answer)⟩
  have actual (i : I) : (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
      (∃ n r, A.JointRun m.policy (A.start (e i)) [] n (out i) r (f i)) ∧
      ∀ j, ∃ q, B.Run (m.read s) (B.start (f i, e j)) (w i j) q := by
    obtain ⟨len, terminal, free, _⟩ := ends i
    have run := runs i
    rw [(matched i).1] at run
    refine ⟨len, terminal, free, ⟨n i, r i, run⟩, ?_⟩
    intro j
    have test := tests i j
    rw [GridOracle.policy, (matched i).1, terminal] at test
    exact ⟨q i j, test⟩
  obtain ⟨γ, law, loss⟩ := risk I e he V m out l s f w reset hl actual p hp
  exact ⟨γ, w, law, fun i => (matched i).2, loss⟩

end Langford
end

/- Part 50: Conclusions -/

/-!
Quantitative and asymptotic statements with an arbitrary private message
from one training example. A coupled test may use either the same label
or an independent label, or any other coupling with both marginals p.
-/
noncomputable section
open Finset
namespace Langford

variable {X Y S U : Type} [DecidableEq X]
variable {A : Trainer Y (X × UnitVal) X S} {result : S → UnitVal}
  {B : Predictor (S × Y) X U} {C : ℝ} {T R L : ℕ} {cyclic : Bool}

/-- Bound for a single joint routine. All actions up to the returned
value, including reads after the last emission, count against T. -/
theorem joint_bound [Fintype Y] (hc : 0 ≤ C) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (large : 16 * T^3 * 4^L ≤ Fintype.card Y) (first : cyclic = true → StartsByTraining A)
    (len : BoundedTraining A T) (risk : JointGuarantee false cyclic A result C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
  obtain ⟨r, hr, fixes, rate⟩ := dense_dyadic.2 (1 / (16 * (1+C))) (by positivity)
  let P := fun y => (A.jointTree result T y).mapReply r
  have lens := (len.grid.machine.finite.mapped hr (fixes _ dense_dyadic.1)).all
  have erased (y : Y) : (P y).train = (A.tree T y).mapReply r := by
    unfold P
    rw [Interaction.train_mapReply, Trainer.jointTree_train]
  have bounded (y : Y) (o : Policy (X × UnitVal) X) :
      0 < ((P y).train.run o []).length ∧ ((P y).train.run o []).length ≤ T := by
    rw [erased]
    exact lens y o
  have reads (y : Y) (o : Policy (X × UnitVal) X) : ((P y).queries o []).length ≤ T := by
    unfold P
    rw [Interaction.queries_mapReply]
    exact A.jointTree_queries result T y _
  have mapped : PrivateRisk (fun y => (P y).train) (fun y o => (P y).answer o []) C r := by
    intro I _ e he o a l b hl ends p hp i
    have ends' (j : I) : ((A.tree T (e j)).mapReply r).run o [] = a j ∧
        (a j).length = l ∧ o (a j) = b := by
      rw [← erased]
      exact ends j
    have h := risk.mapped hT len first hr I e he o a l b hl ends' p hp i
    simp only [P, Interaction.answer_mapReply]
    exact h
  obtain ⟨s, _, M, f, hk, hd, hq, hg⟩ :=
    private_extract (P := P) hc rate fixes bounded reads mapped
  have hn : 16 * T * 4^L ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact retained_size hk hT large
  exact focused_bound M hT hL hc hn hd (diagonal_masking M Dyadic dense_dyadic hc f hq hg)

theorem joint_scalar_exclusion [Fintype Y] (hc : 0 ≤ C) (hT : 1 ≤ T)
    (large : 2 * T^2 < Fintype.card Y) (first : cyclic = true → StartsByTraining A)
    (len : BoundedTraining A T) : ¬ JointGuarantee true cyclic A result C := by
  intro risk
  obtain ⟨r, hr, fixes, rate⟩ := dense_dyadic.2 (1 / (16 * (1+C))) (by positivity)
  have lens := (len.grid.machine.finite.mapped hr (fixes _ dense_dyadic.1)).all
  apply private_scalar_impossible
    (ans := fun y o => (A.jointTree result T y).answer (applyPolicy r o) [])
    hc large rate fixes lens
  intro I _ e he o a l b hl ends p hp i
  exact risk.mapped hT len first hr I e he o a l b hl ends p hp i

/-- The two routines need bounds only on actual executions of the
training algorithm and actual predictions from reachable pairs of states. -/
theorem shared_bound [Fintype Y] (hc : 0 ≤ C) (hT : 1 ≤ T+R) (hL : 1 ≤ L)
    (large : 16 * (T+R)^3 * 4^L ≤ Fintype.card Y)
    (first : cyclic = true → StartsByTraining A)
    (train : BoundedTraining A T) (pred : AfterTraining A B R)
    (risk : SharedGuarantee false cyclic A B C) :
    (L:ℝ)^3 ≤ 299008 * (1+C)^2 * ((T+R : ℕ):ℝ)^2 :=
  joint_bound hc hT hL large (fun h => (first h).compose B) (pred.compose train)
    (risk.joint train pred)

theorem shared_scalar_exclusion [Fintype Y] (hc : 0 ≤ C) (hT : 1 ≤ T+R)
    (large : 2 * (T+R)^2 < Fintype.card Y) (first : cyclic = true → StartsByTraining A)
    (train : BoundedTraining A T) (pred : AfterTraining A B R) :
    ¬ SharedGuarantee true cyclic A B C :=
  fun risk => joint_scalar_exclusion hc hT large (fun h => (first h).compose B)
    (pred.compose train) (risk.joint train pred)

/-- A common hard size for both readings of the mean, both endpoint
rules, all finite feature representations or arbitrary feature types,
and all private messages sent by one fresh training invocation.
The bound on each routine is a multiple of floor(log₂ k) + 1. -/
theorem shared_impossible (C : ℝ) (hc : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (S × Fin k) X U),
        BoundedTraining A (logBudget a k) → AfterTraining A B (logBudget a k) →
          ∀ scalar cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ¬ SharedGuarantee scalar cyclic A B C := by
  obtain ⟨k, L, hk, hL, hT, hn, gap⟩ := hard_size C (a+a) k₀ (by omega)
  have eq : logBudget (a+a) k = logBudget a k + logBudget a k := by
    simp only [logBudget, add_mul]
  rw [eq] at hn hT gap
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B tr pr scalar cy first risk
  cases scalar with
  | false =>
    exact (not_lt_of_ge (shared_bound hc hT hL (by simpa using hn) first tr pr risk)) gap
  | true =>
    refine shared_scalar_exclusion hc hT ?_ first tr pr risk
    rw [Fintype.card_fin]
    let t := logBudget a k + logBudget a k
    have hs : 0 < t^2 := pow_pos hT 2
    have h₁ : t^2 ≤ t^3 := by
      rw [pow_succ t 2]
      simpa only [mul_one] using Nat.mul_le_mul_left (t^2) hT
    have h₂ : 16 * t^3 ≤ 16 * t^3 * 4^L := by
      have hpow : 1 ≤ 4^L := pow_pos (by decide : (0 : ℕ) < 4) L
      simpa only [mul_one] using Nat.mul_le_mul_left (16 * t^3) hpow
    exact lt_of_lt_of_le (by omega : 2 * t^2 < 16 * t^3) (h₂.trans hn)

end Langford
end

/- Part 51: SharedWitness -/

/-!
A single experiment witnesses a strict failure simultaneously for all
couplings. Its support, finite-state oracle, training records, private
states, prediction matrix and input law are fixed before the coupling.
-/
noncomputable section
open Finset
namespace Langford

/-- In particular the same example gives strict gaps for both a repeated
label and an independent draw from the same label distribution. -/
theorem strict_coupling_cases {I : Type} [Fintype I] {p : I → ℝ}
    (hp : Interior p) (w : I → I → UnitVal) {c : ℝ}
    (gap : ∀ γ, Coupling p γ → c < ∑ y, ∑ i, γ y i * ((w y i : ℝ) - p i)^2) :
    c < ∑ i, p i * ((w i i : ℝ) - p i)^2 ∧
    c < ∑ y, ∑ i, p y * p i * ((w y i : ℝ) - p i)^2 := by
  classical
  refine ⟨?_, gap _ (Coupling.product hp)⟩
  simpa [ite_mul] using gap _ (Coupling.same_label hp)

/-- One hard size for all admissible pairs of routines. For each pair and
each applicable protocol, one oracle and one distribution defeat every
coupling. Equal positive record lengths also identify the two conditional
binary risks for every test table. -/
theorem shared_counterexample (C : ℝ) (hc : 0 ≤ C) (a k₀ : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, k₀ < k ∧
      ∀ (X S U : Type) [DecidableEq X] (A : Trainer (Fin k) (X × UnitVal) X S)
        (B : Predictor (S × Fin k) X U),
        BoundedTraining A (logBudget a k) → AfterTraining A B (logBudget a k) →
          ∀ scalar cyclic : Bool, (cyclic = true → StartsByTraining A) →
            ∃ (I : Type) (fi : Fintype I),
              letI : Fintype I := fi
              ∃ (e : I → Fin k) (V : Type) (m : GridOracle X V)
                (out : I → Record X) (l : ℕ) (s : V) (f : I → S)
                (w : I → I → UnitVal) (p : I → ℝ),
                Function.Injective e ∧ Interior p ∧
                (cyclic = true → s = m.start) ∧ 0 < l ∧
                (∀ i, (out i).length = l ∧ m.after (out i) = s ∧ m.tieFree (out i) ∧
                  (∃ n r, A.JointRun m.policy (A.start (e i)) [] n (out i) r (f i)) ∧
                  ∀ j, ∃ q, B.Run (m.read s) (B.start (f i, e j)) (w i j) q) ∧
                (∀ b : Table X, Record.pooledBinaryRisk out p b = Record.binaryRisk out p b) ∧
                (∀ γ, Coupling p γ →
                  C * jointCost scalar out p (m.read s) <
                    ∑ y, ∑ i, γ y i * ((w y i : ℝ) - p i)^2) := by
  classical
  obtain ⟨k, hk, bad⟩ := shared_impossible C hc a k₀ ha
  refine ⟨k, hk, ?_⟩
  intro X S U _ A B tr pr scalar cyclic first
  by_contra noWitness
  apply bad X S U A B tr pr scalar cyclic first
  intro I fi e he V m out l s f w reset hl ends p hp
  by_contra noCoupling
  apply noWitness
  refine ⟨I, fi, ?_⟩
  refine ⟨e, V, m, out, l, s, f, w, p, he, hp, reset, hl, ends, ?_, ?_⟩
  · exact Record.pooledBinaryRisk_eq out hp (l := l) (fun i => (ends i).1)
  · intro γ law
    exact lt_of_not_ge (fun h => noCoupling ⟨γ, law, h⟩)

end Langford
end

/- Part 52: Rate -/

/-!
A single inequality for every label count. This version makes the
(log k)^(3/2) obstruction explicit without asymptotic notation.
-/
noncomputable section
namespace Langford

private theorem sixth_growth (L : ℕ) (hL : 16 ≤ L) : 16 * (L^2)^3 ≤ 4^L := by
  have large : 16 * L^6 ≤ 4^L := by
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have step : (n+1)^6 ≤ 4 * n^6 := by
        refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (8:ℕ)^6 by norm_num)
        calc
          _ = (8*(n+1))^6 := (mul_pow _ _ _).symm
          _ ≤ (9*n)^6 := Nat.pow_le_pow_left (by omega) _
          _ = 9^6 * n^6 := mul_pow _ _ _
          _ ≤ (8^6*4) * n^6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = _ := by ring
      calc
        _ ≤ 16*(4*n^6) := Nat.mul_le_mul_left 16 step
        _ = 4*(16*n^6) := by ring
        _ ≤ 4*4^n := Nat.mul_le_mul_left 4 ih
        _ = 4^(n+1) := by rw [pow_succ, mul_comm]
  simpa only [← pow_mul] using large

/-- The scale-indexed inequality implies an explicit bound in terms of
the bit length of the number of labels. -/
theorem bit_length_bound {k T : ℕ} {C : ℝ} (hc : 0 ≤ C) (ht : 1 ≤ T)
    (obstruction : ∀ L : ℕ, 1 ≤ L → 16 * T^3 * 4^L ≤ k →
      (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2) :
    ((k.log2:ℝ)+1)^3 ≤ 125 * 299008 * (1+C)^2 * (T:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ (1+C)^2 := one_le_pow₀ (by linarith only [hc])
  have h2 : (1:ℝ) ≤ (T:ℝ)^2 := one_le_pow₀ (by exact_mod_cast ht)
  have cost : (1:ℝ) ≤ (1+C)^2 * (T:ℝ)^2 := one_le_mul_of_one_le_of_one_le h1 h2
  by_cases small : k.log2 < 64
  · have hs : (k.log2:ℝ)+1 ≤ 64 := by
      exact_mod_cast (show k.log2 + 1 ≤ 64 by omega)
    have hs3 := pow_le_pow_left₀ (by positivity) hs 3
    linarith only [cost, hs3]
  let L := k.log2 / 4
  have hL : 16 ≤ L := by dsimp [L]; omega
  have nbound : (k.log2:ℝ)+1 ≤ 5*(L:ℝ) := by
    exact_mod_cast (show k.log2 + 1 ≤ 5*L by dsimp [L]; omega)
  have key : (L:ℝ)^3 ≤ 299008 * (1+C)^2 * (T:ℝ)^2 := by
    by_cases big : T ≤ L^2
    · apply obstruction L (by omega)
      have nz : k ≠ 0 := by intro h; simp [h] at small
      calc
        16 * T^3 * 4^L ≤ 16 * (L^2)^3 * 4^L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big 3))
        _ ≤ 4^L * 4^L := Nat.mul_le_mul_right _ (sixth_growth L hL)
        _ = 2^(4*L) := by
          rw [← pow_add]
          change ((2:ℕ)^2)^(L+L) = _
          rw [← pow_mul]
          congr 1
          omega
        _ ≤ 2^k.log2 := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
        _ ≤ k := Nat.log2_self_le nz
    · have hLT : (L:ℝ)^2 ≤ T := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge big))
      have hLL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      calc
        _ ≤ (L:ℝ)^3 * L := le_mul_of_one_le_right (by positivity) hLL
        _ = ((L:ℝ)^2)^2 := by ring
        _ ≤ (T:ℝ)^2 := pow_le_pow_left₀ (by positivity) hLT 2
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [h1])
  have h3 := pow_le_pow_left₀ (by positivity) nbound 3
  linarith only [h3, key]

/-- Every label count and either comparator, separate training and
reachable prediction budgets, arbitrary private message and favorable coupling. -/
theorem shared_rate {Y X S U : Type} [Fintype Y] [DecidableEq X]
    {A : Trainer Y (X × UnitVal) X S} {B : Predictor (S × Y) X U}
    {T R : ℕ} {C : ℝ} {scalar cyclic : Bool} (hc : 0 ≤ C) (ht : 1 ≤ T+R)
    (first : cyclic = true → StartsByTraining A)
    (train : BoundedTraining A T) (pred : AfterTraining A B R)
    (risk : SharedGuarantee scalar cyclic A B C) :
    (((Fintype.card Y).log2:ℝ)+1)^3 ≤ 125 * 299008 * (1+C)^2 * ((T+R:ℕ):ℝ)^2 := by
  apply bit_length_bound hc ht
  intro L hL large
  cases scalar with
  | false => exact shared_bound hc ht hL large first train pred risk
  | true =>
    have hsq : 0 < (T+R)^2 := pow_pos ht 2
    have hcube : (T+R)^2 ≤ (T+R)^3 := by
      rw [pow_succ (T+R) 2]
      simpa only [mul_one] using Nat.mul_le_mul_left ((T+R)^2) ht
    have stretch : 16*(T+R)^3 ≤ 16*(T+R)^3*4^L := by
      have power : 1 ≤ 4^L := by exact Nat.succ_le_of_lt (by positivity)
      simpa only [mul_one] using Nat.mul_le_mul_left (16*(T+R)^3) power
    exact (shared_scalar_exclusion hc ht (by omega) first train pred risk).elim

/-- Failure for every size whose bit length exceeds the stated threshold.
The smaller subsequence in shared_counterexample is unnecessary here. -/
theorem shared_above_cutoff {k a : ℕ} {C : ℝ} (hc : 0 ≤ C) (ha : 1 ≤ a)
    (large : 500 * 299008 * (1+C)^2 * (a:ℝ)^2 < (k.log2:ℝ)+1)
    {X S U : Type} [DecidableEq X] {A : Trainer (Fin k) (X × UnitVal) X S}
    {B : Predictor (S × Fin k) X U} {scalar cyclic : Bool}
    (first : cyclic = true → StartsByTraining A)
    (train : BoundedTraining A (logBudget a k)) (pred : AfterTraining A B (logBudget a k)) :
    ¬ SharedGuarantee scalar cyclic A B C := by
  intro risk
  have ht : 1 ≤ logBudget a k := Nat.mul_pos ha (Nat.succ_pos _)
  have bound := shared_rate hc (by omega : 1 ≤ logBudget a k + logBudget a k) first train pred risk
  rw [Fintype.card_fin] at bound
  have gap := mul_lt_mul_of_pos_right large (show (0:ℝ) < ((k.log2:ℝ)+1)^2 by positivity)
  simp only [logBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at bound
  linarith only [gap, bound]

end Langford
end

/- Part 53: Timing -/

/-!
Two alternative scoring rules for a fresh invocation. Each training tree
ignores the original label, so every label yields the same record. In the
second example the features are distinct. A single table can therefore
store the two replies just before their respective updates. Neither
inequality compares the decoder to the oracle after all updates.
-/
noncomputable section
open Finset
namespace Langford.Timing

variable {X I : Type}

noncomputable def predictor (X : Type) : Decoder X := .stop ⟨1 / 2, by norm_num, by norm_num⟩

theorem predictor_eval (b : Table X) :
    (predictor X).reads b = [] ∧ ((predictor X).eval b : ℝ) = 1 / 2 :=
  ⟨rfl, rfl⟩

theorem half_pointwise {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) :
    (1 / 2 - r)^2 ≤ 1 / 4 := by
  linarith only [mul_nonneg hr (sub_nonneg.mpr hs)]

noncomputable def opposite (v : UnitVal) : UnitVal :=
  if (v : ℝ) < 1 / 2 then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

theorem opposite_error (v : UnitVal) :
    (1 : ℝ) / 4 ≤ ((v : ℝ) - (opposite v : ℝ))^2 := by
  by_cases h : (v : ℝ) < 1 / 2
  · rw [opposite, if_pos h]
    change (1 : ℝ) / 4 ≤ ((v : ℝ) - 1)^2
    linarith only [h, sq_nonneg ((v : ℝ) - 1 / 2)]
  · rw [opposite, if_neg h]
    change (1 : ℝ) / 4 ≤ ((v : ℝ) - 0)^2
    linarith only [le_of_not_gt h, sq_nonneg ((v : ℝ) - 1 / 2)]

noncomputable def readFirst (x : X) : Training X := .read x fun v => .emit (x, opposite v) .stop

noncomputable def zeroTarget : UnitVal := ⟨0, le_rfl, zero_le_one⟩

noncomputable def emitFirst (a b : X) : Training X := .emit (a, zeroTarget) (readFirst b)

theorem runs (o : Policy (X × UnitVal) X) (a b : X) :
    (readFirst b).run o [] = [(b, opposite (o [] b))] ∧
    (readFirst b).probes o [] = [([], b)] ∧
    (emitFirst a b).run o [] = [(a, zeroTarget), (b, opposite (o [(a, zeroTarget)] b))] ∧
    (emitFirst a b).probes o [] = [([(a, zeroTarget)], b)] :=
  ⟨rfl, rfl, rfl, rfl⟩

variable [Fintype I] {p : I → ℝ}

noncomputable def halfRisk (p : I → ℝ) : ℝ := ∑ i, p i * (1 / 2 - p i)^2

theorem half_average (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    halfRisk p ≤ 1 / 4 := by
  calc
    _ ≤ ∑ i, p i * (1 / 4) := by
      apply sum_le_sum
      intro i _
      have hi : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans_eq hn
      exact mul_le_mul_of_nonneg_left (half_pointwise (hp i) hi) (hp i)
    _ = _ := by rw [← sum_mul, hn, one_mul]

variable [DecidableEq X]

/-- The marked feature occurs once in every copy of the same record. -/
private theorem marked_row (hn : ∑ i, p i = 1) (h : Record X) (b : Table X) (x : X)
    (hl : 0 < h.length) (hc : Record.count x h = 1)
    (ht : Record.total x h = (opposite (b x) : ℝ)) :
    (1 / 4 : ℝ) / h.length ≤ Record.binaryRisk (fun _ : I => h) p b := by
  obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ j, p j ≠ 0 by rw [hn]; exact one_ne_zero)
  have hx : x ∈ Record.rows h := (Record.count_pos x h).mp (by rw [hc]; exact zero_lt_one)
  have mem : x ∈ Record.unionRows (fun _ : I => h) := mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hh : (0 : ℝ) < h.length := Nat.cast_pos.mpr hl
  have hm : Record.moment h x / Record.freq h x = (opposite (b x) : ℝ) := by
    rw [Record.moment, Record.freq, ht, hc, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hh.ne']
  simp only [Record.binaryRisk, Record.mass, Record.firstMoment, ← Finset.mul_sum, hn, mul_one]
  refine le_trans ?_ (single_le_sum
    (f := fun y => Record.freq h y * ((b y : ℝ) - Record.moment h y / Record.freq h y)^2)
    (fun y _ => mul_nonneg ((Record.bounds h y).1.trans (Record.bounds h y).2) (sq_nonneg _)) mem)
  dsimp only
  rw [hm, Record.freq, hc]
  exact (div_le_div_of_nonneg_right (opposite_error (b x)) hh.le).trans_eq (by ring)

/-- Scoring the only feature at the initial table gives ratio at most one. -/
theorem initial_bound (o : Policy (X × UnitVal) X) (x : X)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    let c := Record.binaryRisk (fun _ : I => (readFirst x).run o []) p (o [])
    1 / 4 ≤ c ∧ halfRisk p ≤ c := by
  have h := marked_row hn [(x, opposite (o [] x))] (o []) x (by simp)
    (by simp [Record.count]) (by simp [Record.total])
  norm_num at h
  exact ⟨h, (half_average hp hn).trans h⟩

/-- The pre-update table only matters at the two emitted features. -/
noncomputable def beforeUpdates (o : Policy (X × UnitVal) X) (a : X) : Table X :=
  fun x => if x = a then o [] a else o [(a, zeroTarget)] x

theorem beforeUpdates_values (o : Policy (X × UnitVal) X) {a b : X} (hab : a ≠ b) :
    beforeUpdates o a a = o [] a ∧ beforeUpdates o a b = o [(a, zeroTarget)] b := by
  simp [beforeUpdates, Ne.symm hab]

/-- With distinct features, scoring each just before its own update gives
ratio at most two, even though the first action is training. -/
theorem occurrence_bound (o : Policy (X × UnitVal) X) {a b : X} (hab : a ≠ b)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    let c := Record.binaryRisk (fun _ : I => (emitFirst a b).run o []) p (beforeUpdates o a)
    1 / 8 ≤ c ∧ halfRisk p ≤ 2 * c := by
  have h := marked_row hn [(a, zeroTarget), (b, opposite (o [(a, zeroTarget)] b))]
    (beforeUpdates o a) b (by simp) (by simp [Record.count, Ne.symm hab])
    (by simp [Record.total, beforeUpdates, Ne.symm hab])
  norm_num at h
  refine ⟨h, (half_average hp hn).trans ?_⟩
  exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 2 * (1 / 8)) (mul_le_mul_of_nonneg_left h (by norm_num))

end Langford.Timing
end
