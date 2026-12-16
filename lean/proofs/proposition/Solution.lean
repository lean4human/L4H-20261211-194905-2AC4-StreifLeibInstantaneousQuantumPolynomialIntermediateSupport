import Target

private abbrev Bits := Fin 3 → Bool

private noncomputable def energy (x : Bits) : ℝ :=
  if x 0 = true ∧ x 1 = true then Real.pi else 0

private def phaseSign (x : Bits) : ℤ :=
  if x 0 = true ∧ x 1 = true then -1 else 1

private def inner (t x : Bits) : ℕ :=
  ∑ j : Fin 3, if t j = true ∧ x j = true then 1 else 0

private def support : Finset Bits :=
  Finset.univ.filter fun t => t 2 = false

private theorem complex_phase (x : Bits) :
    Complex.exp (-Complex.I * (energy x : ℂ)) = (phaseSign x : ℂ) := by
  by_cases h : x 0 = true ∧ x 1 = true
  · simp only [energy, phaseSign, ite_eq_left h, Int.cast_neg, Int.cast_one]
    rw [neg_mul, mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · simp [energy,phaseSign,h]

private theorem integer_support : ∀ t : Bits,
    (∑ x : Bits, (-1 : ℤ) ^ inner t x * phaseSign x) ≠ 0 ↔ t ∈ support := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply h 3 energy support (by decide) (by decide)
  intro t
  change (∑ x : Bits, (-1 : ℂ) ^ inner t x * Complex.exp (-Complex.I * (energy x : ℂ))) /
    (2 : ℂ)^3 ≠ 0 ↔ t ∈ support
  have he : (∑ x : Bits, (-1 : ℂ) ^ inner t x * Complex.exp (-Complex.I * (energy x : ℂ))) =
      ((∑ x : Bits, (-1 : ℤ) ^ inner t x * phaseSign x) : ℂ) := by
    push_cast
    simp only [complex_phase]
  rw [he]
  have hden : (2 : ℂ)^3 ≠ 0 := by norm_num
  constructor
  · intro hn
    apply (integer_support t).mp
    intro hz
    have hcast : ((∑ x : Bits, (-1 : ℤ) ^ inner t x * phaseSign x) : ℂ) = 0 := by
      exact_mod_cast hz
    exact hn (by rw [hcast, zero_div])
  · intro ht
    apply div_ne_zero _ hden
    exact_mod_cast (integer_support t).mpr ht
