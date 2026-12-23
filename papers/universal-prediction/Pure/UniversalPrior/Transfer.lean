import Pure.UniversalPrior.Forecast
import Pure.UniversalPrior.Binary
import Pure.UniversalPrior.PatternRecurrence

/-! From a bounded branch and the endpoint inequalities for digits `0` and
`2^k-1` to a random history with positive-density actual-bit forecast errors. -/
namespace UniversalPrior

variable {r : Word → ℝ}

/-- Domination of the fair coin gives a uniform positive lower bound. -/
theorem Dominant.pos (hd : Dominant r) (x : Word) : 0 < r x := by
  have hs : Super (fun _ => 1) := ⟨fun _ => zero_le_one, le_rfl, fun _ => by norm_num⟩
  have hl : Lower (fun _ : Word => 1) := by
    refine ⟨fun _ => (1,0), Primrec.const _, fun _ _ => ?_, fun _ q hq => ⟨0, ?_⟩⟩
    · simp [val]
    · simpa [val] using hq
  obtain ⟨c, hc, h⟩ := hd _ hs hl
  exact hc.trans_le (by simpa using h x)

/-- Boundedness of the dominant ratio controls every lower semicomputable
supermartingale on the same history. -/
theorem Dominant.random (hd : Dominant r) {α : ℕ → Bool}
    (h : ∃ C, ∀ n, r (pref α n) ≤ C) : Random α := by
  obtain ⟨C, hC⟩ := h
  intro s hs hl
  obtain ⟨c, hc, hcs⟩ := hd s hs hl
  refine ⟨C/c, fun n => (le_div_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  exact (hcs _).trans (hC n)

theorem transfer (hr : Super r) (hd : Dominant r) (α : ℕ → Bool) (k : ℕ) (hk : 0 < k)
    (hb : ∀ n, r (pref α (n*k)) ≤ 3)
    (lo : ∀ n, pref α ((n+1)*k) = pref α (n*k) ++ bits k 0 → r (pref α (n*k)) ≤ 2 + 1/(2:ℝ)^k)
    (hi : ∀ n, pref α ((n+1)*k) = pref α (n*k) ++ bits k (2^k-1) →
      2 + 2/(2:ℝ)^k < r (pref α (n*k))) : Random α ∧ Errors r α ∧ DenseErrors r α := by
  have ha := hd.random (bound_between hr α k hk hb)
  have rise (n : ℕ) (h : pref α ((n+2)*k) =
      pref α (n*k) ++ List.replicate k false ++ List.replicate k true) :
      r (pref α (n*k)) ≤ 2 + 1/(2:ℝ)^k ∧ 2 + 2/(2:ℝ)^k < r (pref α ((n+1)*k)) := by
    let y := List.ofFn (fun i : Fin k => α ((n+1)*k + i.val))
    have he : pref α ((n+2)*k) = pref α ((n+1)*k) ++ y := by
      rw [Nat.succ_mul (n+1)]; unfold pref; rw [List.ofFn_add]; rfl
    have mid := List.append_inj_left (he.symm.trans h) (by simp [pref, Nat.succ_mul])
    exact ⟨lo n (by rwa [bits_zero]), hi (n+1) (by rw [bits_last, mid]; exact h)⟩
  refine ⟨ha, errors hr hd.pos α k hk ?_,
    errorsDensity hr hd.pos α k hk _ (recurrentDensity ha k hk) (fun i => rise (2*i))⟩
  intro N
  obtain ⟨n, hn, he⟩ := recur ha k hk N
  exact ⟨n, hn, rise n he⟩

end UniversalPrior
