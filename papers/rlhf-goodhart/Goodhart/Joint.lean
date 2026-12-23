import Goodhart.Transfer
import Goodhart.BestShape
import Goodhart.Transition

/-! Necessary and sufficient shape guarantees, uniformly over references.
Identify both optimizer laws with the ordered learned blocks low / safe / high. -/
noncomputable section
namespace Goodhart.Shape
open Real Set
variable {n : ℕ} (s r : Fin (n+1) → ℝ)

theorem forbidden_iff (hs : StrictMono s) (b : Bool) (k : ℕ) :
    ((∀ q, ¬ Occurs (slope q s r) b k) ↔ ¬ Occurs (delta r) b k) ∧
    ((∀ P : CDF n, ¬ Occurs (increment P.F r) b k) ↔ ¬ Occurs (delta r) b k) := by
  obtain ⟨q,hq⟩ := gibbs_sharp s r hs
  obtain ⟨P,hP⟩ := bon_sharp r
  exact ⟨⟨fun h => mt (hq b k).mpr (h q),fun h q' e => h (gibbs_transfer q' s r hs
    (e.map (t := Subtype.val) (fun _ _ e => e) (fun _ _ e => e)))⟩,
    ⟨fun h => mt (hP b k).mpr (h P),fun h P' => mt (bon_transfer P' r) h⟩⟩

theorem atMost_iff (hs : StrictMono s) (k : ℕ) :
    ((∀ q, AtMost (slope q s r) k) ↔ AtMost (delta r) k) ∧
    ((∀ P : CDF n, AtMost (increment P.F r) k) ↔ AtMost (delta r) k) := by
  constructor
  · exact ⟨fun h b => (forbidden_iff s r hs b _).1.mp (fun q => h q b),
      fun h q b => (forbidden_iff s r hs b _).1.mpr (h b) q⟩
  · exact ⟨fun h b => (forbidden_iff s r hs b _).2.mp (fun P => h P b),
      fun h P b => (forbidden_iff s r hs b _).2.mpr (h b) P⟩

theorem peak_iff (hs : StrictMono s) :
    ((∀ q, SinglePeak (slope q s r)) ↔ SinglePeak (delta r)) ∧
    ((∀ P : CDF n, SinglePeak (increment P.F r)) ↔ SinglePeak (delta r)) :=
  forbidden_iff s r hs false 1

variable (R : Stakes) (S : Source) (u : ℝ)

def blocks : Fin 3 → ℝ := ![R.low u,0,R.high u]
def scores : Fin 3 → ℝ := ![-1,0,1]
def base (S : Source) : Reference (Fin 3) where
  p := ![S.r,S.safe,S.r]
  pos := by intro i; fin_cases i <;> first | exact S.pos | exact S.safe_pos
  prob := by
    refine ⟨fun i => ?_,?_⟩
    · fin_cases i <;> first | exact S.pos.le | exact S.safe_pos.le
    · simp [Fin.sum_univ_three,Source.safe]; ring

def cuts (S : Source) : CDF 2 where
  F := ![S.r,1-S.r]
  mono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i; change S.r < 1-S.r; linarith [S.room]
  pos := by intro i; fin_cases i; exact S.pos; exact sub_pos.mpr S.r_lt
  lt := by intro i; fin_cases i; exact S.r_lt; exact sub_lt_self 1 S.pos

lemma scores_mono : StrictMono scores := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i
  · change (-1:ℝ) < 0; norm_num
  · exact zero_lt_one

lemma learned_gibbs (t : ℝ) : (base S).curve scores (blocks R u) t =
    R.result (S.path (exp (-t))) u := by
  rw [curve_eq,ratio_shift]
  simp [ratio,poly,shift,Fin.sum_univ_three,base,scores,blocks,Stakes.result,Source.path,
    tri,Source.denom,exp_neg]
  have ht := (exp_pos t).ne'
  field_simp
  ring_nf
  rw [mul_two,exp_add,← sq]

lemma learned_bon : best (cuts S).F (blocks R u) = R.search S u := by
  funext m
  rw [summation,Stakes.search_eq,Fin.sum_univ_two]
  change R.high u - ((0-R.low u)*S.r^(m+1)+(R.high u-0)*(1-S.r)^(m+1)) = _
  ring

lemma block_peak (hu : 1/2 < u) : SinglePeak (delta (blocks R u)) := by
  rintro ⟨i,hi⟩
  cases hi with
  | @step _ j _ _ h hlt _ =>
    have e : i = 0 := by omega
    subst i
    exact (sub_pos.mpr (R.low_neg hu)).not_gt (show 0 - R.low u < 0 from h)

/-- The minimax learned block law inherits the hill constraint even if we vary
all the reference masses and score gaps after fixing the conditional rewards. -/
theorem learned_shape (hu : 1/2 < u) :
    (∀ (f : Fin 3 → ℝ), StrictMono f → ∀ q, SinglePeak (slope q f (blocks R u))) ∧
    (∀ P : CDF 2, SinglePeak (increment P.F (blocks R u))) ∧
    (Occurs (delta (blocks R u)) false 0 ↔ R.a/(R.a+R.b) < 1-u) := by
  have hp := block_peak R u hu
  refine ⟨fun f hf => (peak_iff f _ hf).1.mpr hp,(peak_iff scores _ scores_mono).2.mpr hp,?_⟩
  rw [div_lt_iff₀ (add_pos R.pos R.bpos)]
  constructor
  · rintro ⟨i,hi⟩
    have e := hi.first
    fin_cases i
    · exact ((sub_pos.mpr (R.low_neg hu)).not_gt (show 0-R.low u < 0 from e)).elim
    · have he : R.high u - 0 < 0 := e
      unfold Stakes.high at he; linarith
  · intro e
    refine ⟨1,.single ?_⟩
    change R.high u - 0 < 0
    unfold Stakes.high; linarith

end Goodhart.Shape
