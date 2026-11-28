/-
Formalization of the central result of

  L. Garicano and L. Rayo, *Training in the Age of AI: A Theory of Career Viability*,
  CEPR Discussion Paper DP20634 (v. 2), March 2026.

What is formalized
------------------
* Eq. (5)/(6): duration `T(u)` and gross profit `Π(u) = (u/r) log(fmax/u)` of the canonical
  apprenticeship that starts at output `u`, including the fact that `Π(u)` *is* the discounted
  integral of output along the flat present-value path (4).
* The calculus in the proof of Proposition 1: `∂Π/∂u = (log(fmax/u) - 1)/r`,
  `∂²Π/∂u² = -1/(r u) < 0`, strict concavity, and the unique unconstrained maximizer `fmax/e`.
* **Proposition 1** (optimal contract): full-length regime (`R ≥ e`) and compressed regime
  (`R < e`), with the optimal start `u*`, duration `T*`, and profit `Π*`.
* **Corollary 1** (career viability): (a) interior safety for `R(θ) ≥ e`;
  (b) in the compressed regime profits can be made smaller than any fixed cost.

What is taken as given
----------------------
Lemma 1 (the reduction of the general dynamic contracting problem to the one-parameter family of
canonical paths indexed by `u ∈ [fmin, fmax]`) and Appendix A are *not* formalized: as in the
paper's proof of Proposition 1, we start from the reduced problem `max_{u ∈ [fmin, fmax]} Π(u)`.
-/
import Mathlib

open Real Set

noncomputable section

namespace CareerViability

/-! ## The reduced problem -/

/-- Eq. (5): duration of the canonical apprenticeship that starts at output `u`. -/
def duration (r fmax u : ℝ) : ℝ := 1 / r * log (fmax / u)

/-- Eq. (6): gross training profit of the canonical apprenticeship that starts at output `u`. -/
def profit (r fmax u : ℝ) : ℝ := u / r * log (fmax / u)

/-- Expertise leverage ratio, eq. (1). -/
def leverage (fmin fmax : ℝ) : ℝ := fmax / fmin

/-- Optimal (maximized) training profit `Π*` over feasible starting values `[fmin, fmax]`. -/
def optProfit (r fmin fmax : ℝ) : ℝ := sSup (profit r fmax '' Icc fmin fmax)

/-- `x` is the unique maximizer of `g` on `S`. -/
def IsUniqueMaximizer (S : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y ≠ x → g y < g x

lemma IsUniqueMaximizer.isGreatest {S : Set ℝ} {g : ℝ → ℝ} {x : ℝ}
    (h : IsUniqueMaximizer S g x) : IsGreatest (g '' S) (g x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyx : y = x
  · rw [hyx]
  · exact (h.2 y hy hyx).le

/-! ## Eq. (6): profit is the discounted output along the canonical path -/

/-- The flat present-value output path (4): `f(X(t), θ) = e^{-r(T - t)} fmax`. -/
def canonicalPath (r fmax T t : ℝ) : ℝ := exp (-r * (T - t)) * fmax

/-- The canonical path with duration `T(u)` starts at output `u`. -/
lemma canonicalPath_zero {r fmax u : ℝ} (hr : 0 < r) (hu : 0 < u) (hF : 0 < fmax) :
    canonicalPath r fmax (duration r fmax u) 0 = u := by
  unfold canonicalPath duration
  have : -r * (1 / r * log (fmax / u) - 0) = -log (fmax / u) := by field_simp; ring
  rw [this, exp_neg, exp_log (div_pos hF hu)]
  field_simp

/-- Eq. (6): `∫₀ᵀ e^{-rt} f(X(t),θ) dt = (u/r) log(fmax/u)` along the canonical path. -/
theorem integral_canonicalPath {r fmax u : ℝ} (hr : 0 < r) (hu : 0 < u) (hF : 0 < fmax) :
    ∫ t in (0)..(duration r fmax u), exp (-r * t) * canonicalPath r fmax (duration r fmax u) t
      = profit r fmax u := by
  set T := duration r fmax u with hT
  -- along the canonical path the discounted integrand is constant: `e^{-rT} fmax = u`
  have hconst : ∀ t, exp (-r * t) * canonicalPath r fmax T t = u := by
    intro t
    have h0 := canonicalPath_zero hr hu hF
    rw [← hT] at h0
    unfold canonicalPath at h0 ⊢
    rw [← mul_assoc, ← exp_add]
    convert h0 using 3
    ring
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold profit
  rw [hT, duration]
  ring

/-! ## Calculus: derivatives and strict concavity (proof of Proposition 1) -/

variable {r fmax : ℝ}

/-- `∂Π/∂u = (1/r) (log(fmax/u) - 1)`. -/
lemma hasDerivAt_profit (hF : 0 < fmax) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (profit r fmax) (1 / r * (log (fmax / u) - 1)) u := by
  -- on `u > 0`, `Π(u) = u/r * (log fmax - log u)`
  have heq : (fun v => v / r * (log fmax - log v)) =ᶠ[nhds u] profit r fmax := by
    filter_upwards [lt_mem_nhds hu] with v hv
    simp [profit, log_div hF.ne' hv.ne']
  have h := ((hasDerivAt_id u).div_const r).mul ((hasDerivAt_log hu.ne').const_sub (log fmax))
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [log_div hF.ne' hu.ne']
  simp only [id]
  field_simp
  ring

lemma deriv_profit (hF : 0 < fmax) {u : ℝ} (hu : 0 < u) :
    deriv (profit r fmax) u = 1 / r * (log (fmax / u) - 1) :=
  (hasDerivAt_profit hF hu).deriv

/-- `∂²Π/∂u² = -1/(r u)`. -/
lemma hasDerivAt_deriv_profit (hF : 0 < fmax) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (profit r fmax)) (-1 / (r * u)) u := by
  have heq : (fun v => 1 / r * (log fmax - log v - 1)) =ᶠ[nhds u] deriv (profit r fmax) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    rw [deriv_profit hF hv, log_div hF.ne' hv.ne']
  have h := (((hasDerivAt_log hu.ne').const_sub (log fmax)).sub_const 1).const_mul (1 / r)
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp

lemma second_deriv_profit_neg (hr : 0 < r) (hF : 0 < fmax) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (profit r fmax)) u < 0 := by
  rw [(hasDerivAt_deriv_profit hF hu).deriv, neg_div]
  exact neg_neg_of_pos (by positivity)

lemma continuousOn_profit (hF : 0 < fmax) : ContinuousOn (profit r fmax) (Ioi 0) :=
  fun _ hu => (hasDerivAt_profit hF hu).continuousAt.continuousWithinAt

/-- `Π(·; θ)` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_profit (hr : 0 < r) (hF : 0 < fmax) :
    StrictConcaveOn ℝ (Ioi 0) (profit r fmax) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0) (continuousOn_profit hF)
  intro u hu
  rw [interior_Ioi] at hu
  simpa using second_deriv_profit_neg hr hF hu

/-- `Π` is strictly increasing on `(0, fmax/e]`. -/
lemma strictMonoOn_profit (hr : 0 < r) (hF : 0 < fmax) :
    StrictMonoOn (profit r fmax) (Ioc 0 (fmax / exp 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    ((continuousOn_profit hF).mono Ioc_subset_Ioi_self)
  intro u hu
  rw [interior_Ioc] at hu
  rw [deriv_profit hF hu.1]
  have : 1 < log (fmax / u) := by
    rw [lt_log_iff_exp_lt (div_pos hF hu.1), lt_div_iff₀ hu.1, mul_comm,
      ← lt_div_iff₀ (exp_pos 1)]
    exact hu.2
  have : 0 < 1 / r := by positivity
  nlinarith

/-- `Π` is strictly decreasing on `[fmax/e, ∞)`. -/
lemma strictAntiOn_profit (hr : 0 < r) (hF : 0 < fmax) :
    StrictAntiOn (profit r fmax) (Ici (fmax / exp 1)) := by
  have hpos : 0 < fmax / exp 1 := div_pos hF (exp_pos 1)
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_profit hF).mono fun u hu => lt_of_lt_of_le hpos hu)
  intro u hu
  rw [interior_Ici] at hu
  have hu0 : 0 < u := hpos.trans hu
  rw [deriv_profit hF hu0]
  have : log (fmax / u) < 1 := by
    rw [log_lt_iff_lt_exp (div_pos hF hu0), div_lt_iff₀ hu0, mul_comm,
      ← div_lt_iff₀ (exp_pos 1)]
    exact hu
  have : 0 < 1 / r := by positivity
  nlinarith

/-- The unconstrained problem: `u = fmax/e` is the unique maximizer of `Π` on `(0, ∞)`. -/
theorem isUniqueMaximizer_unconstrained (hr : 0 < r) (hF : 0 < fmax) :
    IsUniqueMaximizer (Ioi 0) (profit r fmax) (fmax / exp 1) := by
  have hpos : 0 < fmax / exp 1 := div_pos hF (exp_pos 1)
  refine ⟨hpos, fun y hy hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictMonoOn_profit hr hF ⟨hy, h.le⟩ ⟨hpos, le_rfl⟩ h
  · exact strictAntiOn_profit hr hF (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

lemma duration_at_interior (_hr : 0 < r) (hF : 0 < fmax) :
    duration r fmax (fmax / exp 1) = 1 / r := by
  unfold duration
  rw [div_div_cancel₀ hF.ne', log_exp, mul_one]

lemma profit_at_interior (_hr : 0 < r) (hF : 0 < fmax) :
    profit r fmax (fmax / exp 1) = fmax / (r * exp 1) := by
  unfold profit
  rw [div_div_cancel₀ hF.ne', log_exp, mul_one, div_div, mul_comm]

/-! ## Proposition 1 (optimal contract) -/

variable {fmin : ℝ}

/-- **Proposition 1, full-length regime.** If `R(θ) ≥ e` then
`u* = fmax/e`, `T* = 1/r`, `Π* = fmax/(r e)`. -/
theorem prop1_full_length (hr : 0 < r) (hmin : 0 < fmin)
    (hR : exp 1 ≤ leverage fmin fmax) :
    IsUniqueMaximizer (Icc fmin fmax) (profit r fmax) (fmax / exp 1) ∧
    duration r fmax (fmax / exp 1) = 1 / r ∧
    optProfit r fmin fmax = fmax / (r * exp 1) := by
  unfold leverage at hR
  have hF : 0 < fmax := by
    have := lt_of_lt_of_le (exp_pos 1) hR
    exact (div_pos_iff_of_pos_right hmin).1 this
  -- feasibility of the interior solution: `fmax/e ≥ fmin ⟺ R ≥ e`
  have hfeas : fmin ≤ fmax / exp 1 := by
    rw [le_div_iff₀ (exp_pos 1), mul_comm, ← le_div_iff₀ hmin]
    exact hR
  have hle : fmax / exp 1 ≤ fmax := div_le_self hF.le (one_le_exp zero_le_one)
  have hmax : IsUniqueMaximizer (Icc fmin fmax) (profit r fmax) (fmax / exp 1) :=
    ⟨⟨hfeas, hle⟩, fun y hy hne =>
      (isUniqueMaximizer_unconstrained hr hF).2 y (hmin.trans_le hy.1) hne⟩
  refine ⟨hmax, duration_at_interior hr hF, ?_⟩
  rw [optProfit, hmax.isGreatest.csSup_eq, profit_at_interior hr hF]

/-- **Proposition 1, compressed regime.** If `1 ≤ R(θ) < e` then
`u* = fmin`, `T* = (1/r) log R`, `Π* = (fmin/r) log R`. -/
theorem prop1_compressed (hr : 0 < r) (hmin : 0 < fmin) (hminmax : fmin ≤ fmax)
    (hR : leverage fmin fmax < exp 1) :
    IsUniqueMaximizer (Icc fmin fmax) (profit r fmax) fmin ∧
    duration r fmax fmin = 1 / r * log (leverage fmin fmax) ∧
    optProfit r fmin fmax = fmin / r * log (leverage fmin fmax) := by
  unfold leverage at hR ⊢
  have hF : 0 < fmax := hmin.trans_le hminmax
  -- the interior maximizer violates feasibility: `fmax/e < fmin`
  have hinf : fmax / exp 1 < fmin := by
    rw [div_lt_iff₀ (exp_pos 1), mul_comm, ← div_lt_iff₀ hmin]
    exact hR
  -- on `[fmin, fmax] ⊆ [fmax/e, ∞)` profit is strictly decreasing, so the boundary is optimal
  have hmax : IsUniqueMaximizer (Icc fmin fmax) (profit r fmax) fmin := by
    refine ⟨⟨le_rfl, hminmax⟩, fun y hy hne => ?_⟩
    exact strictAntiOn_profit hr hF (mem_Ici.2 hinf.le) (mem_Ici.2 (hinf.le.trans hy.1))
      (lt_of_le_of_ne hy.1 (Ne.symm hne))
  refine ⟨hmax, rfl, ?_⟩
  rw [optProfit, hmax.isGreatest.csSup_eq]
  rfl

/-- `Π*` never exceeds the unconstrained optimum `fmax/(r e)`. -/
lemma optProfit_le (hr : 0 < r) (hmin : 0 < fmin) (hminmax : fmin ≤ fmax) :
    optProfit r fmin fmax ≤ fmax / (r * exp 1) := by
  have hF : 0 < fmax := hmin.trans_le hminmax
  have hne : (profit r fmax '' Icc fmin fmax).Nonempty := ⟨_, fmin, ⟨le_rfl, hminmax⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← profit_at_interior hr hF]
  by_cases hyx : y = fmax / exp 1
  · rw [hyx]
  · exact ((isUniqueMaximizer_unconstrained hr hF).2 y (hmin.trans_le hy.1) hyx).le

/-! ## Corollary 1 (career viability)

The state of AI is `θ ∈ [0, 1)`; `fmin θ = f(θ, θ)` and `fmax θ = f(1, θ)`.
From Assumption 1 we use: `0 < fmin θ ≤ fmax θ` and `fmax` weakly increasing in `θ`. -/

/-- **Corollary 1 (a), interior safety.** If `R(θ) ≥ e`, then `Π*(θ) ≥ Π*(0)`; in particular a
career that is profitable before AI (`Π*(0) > F`, Assumption 2) remains profitable. -/
theorem cor1_interior_safety (fmin fmax : ℝ → ℝ) (hr : 0 < r)
    (hpos : ∀ θ ∈ Ico (0 : ℝ) 1, 0 < fmin θ)
    (hle : ∀ θ ∈ Ico (0 : ℝ) 1, fmin θ ≤ fmax θ)
    (hmono : MonotoneOn fmax (Ico 0 1))
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hR : exp 1 ≤ leverage (fmin θ) (fmax θ))
    {F : ℝ} (hpre : F < optProfit r (fmin 0) (fmax 0)) :
    optProfit r (fmin 0) (fmax 0) ≤ optProfit r (fmin θ) (fmax θ) ∧
    F < optProfit r (fmin θ) (fmax θ) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have key : optProfit r (fmin 0) (fmax 0) ≤ optProfit r (fmin θ) (fmax θ) := by
    rw [(prop1_full_length hr (hpos θ hθ) hR).2.2]
    calc optProfit r (fmin 0) (fmax 0)
        ≤ fmax 0 / (r * exp 1) := optProfit_le hr (hpos 0 h0) (hle 0 h0)
      _ ≤ fmax θ / (r * exp 1) := by
          gcongr
          exact hmono h0 hθ hθ.1
  exact ⟨key, hpre.trans_le key⟩

/-- **Corollary 1 (b), career uncertainty.** In the compressed regime profits
`(fmin/r) log R` become arbitrarily small as `R ↓ 1`: for every fixed cost `F > 0` there is a
leverage ratio threshold `δ ∈ (1, e]` below which the senior cannot recover `F`. -/
theorem cor1_career_uncertainty (hr : 0 < r) (hmin : 0 < fmin) {F : ℝ} (hFpos : 0 < F) :
    ∃ δ, 1 < δ ∧ δ ≤ exp 1 ∧ ∀ fmax, fmin ≤ fmax → leverage fmin fmax < δ →
      optProfit r fmin fmax < F := by
  refine ⟨min (exp 1) (1 + r * F / fmin), ?_, min_le_left _ _, ?_⟩
  · refine lt_min ?_ ?_
    · exact one_lt_exp_iff.2 zero_lt_one
    · have : 0 < r * F / fmin := by positivity
      linarith
  intro fmax hminmax hR
  have hRe : leverage fmin fmax < exp 1 := hR.trans_le (min_le_left _ _)
  rw [(prop1_compressed hr hmin hminmax hRe).2.2]
  have hRpos : 0 < leverage fmin fmax := div_pos (hmin.trans_le hminmax) hmin
  have hlog : log (leverage fmin fmax) < r * F / fmin := by
    have := log_le_sub_one_of_pos hRpos
    have := hR.trans_le (min_le_right _ _)
    linarith
  calc fmin / r * log (leverage fmin fmax) < fmin / r * (r * F / fmin) := by
        gcongr
    _ = F := by field_simp

end CareerViability
