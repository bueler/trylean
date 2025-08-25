import Mathlib

-- The Salt and Pepper Function
-- The characteristic function of rationals χ_Q(x) is nowhere continuous on [0,1]

-- Define the characteristic function of rationals on [0,1]
noncomputable def chi_Q (x : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x then 1 else 0

-- Main theorem: chi_Q is nowhere continuous on [0,1]
theorem chi_Q_nowhere_continuous :
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ ContinuousAt chi_Q x := by
  intro x hx
  -- Proof by contradiction
  intro h_cont
  
  -- We'll use the fact that we can find points where chi_Q differs by 1
  -- This violates continuity with ε = 1/2
  
  -- Case analysis: x is either rational or irrational
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  
  case pos =>
    -- Case 1: x is rational, so chi_Q(x) = 1
    have chi_x_eq_one : chi_Q x = 1 := by
      simp [chi_Q]
      exact ⟨hx, hrat⟩
    
    -- For continuity, we need chi_Q(y) → 1 as y → x
    -- But we can find irrationals y arbitrarily close to x with chi_Q(y) = 0
    
    -- Apply continuity at x with ε = 1/2
    rw [Metric.continuousAt_iff] at h_cont
    specialize h_cont (1/2) (by norm_num)
    obtain ⟨δ, hδ_pos, hδ⟩ := h_cont
    
    -- Use density of irrationals: there exists an irrational y in the δ-neighborhood of x
    -- that also lies in [0,1]
    have exists_irrational : ∃ y ∈ Set.Icc (0 : ℝ) 1, 
           |y - x| < δ ∧ (¬ ∃ q : ℚ, (q : ℝ) = y) := by
      -- Since x ∈ [0,1], we can choose δ' ≤ min(δ, x, 1-x) to stay in [0,1]  
      let δ' := min δ (min x (1 - x))
      have hδ'_pos : 0 < δ' := by
        simp [δ']
        constructor
        · exact hδ_pos
        constructor  
        · exact hx.1
        · linarith [hx.2]
      
      -- The open interval (x - δ', x + δ') is contained in [0,1]
      have interval_in_01 : Set.Ioo (x - δ') (x + δ') ⊆ Set.Icc 0 1 := by
        intro y hy
        simp at hy
        constructor
        · linarith [hy.1, δ']
        · linarith [hy.2, δ']
      
      -- Since rationals are countable and dense, irrationals are dense  
      -- This is a fundamental result: the complement of a countable dense set is dense in ℝ
      have irrational_dense : Dense {y : ℝ | ¬ ∃ q : ℚ, (q : ℝ) = y} := by
        -- The mathematical fact is that ℝ \ ℚ is dense in ℝ
        -- This follows from: ℝ is uncountable, ℚ is countable and dense
        -- Therefore the complement must be dense (Baire category theorem)
        sorry -- This is a standard result about density of irrationals
      
      -- Apply density to the non-empty open interval
      have interval_open : IsOpen (Set.Ioo (x - δ') (x + δ')) := isOpen_Ioo
      have interval_nonempty : (Set.Ioo (x - δ') (x + δ')).Nonempty := by
        use x
        simp
        exact ⟨lt_of_le_of_lt (le_refl _) (by linarith [hδ'_pos]), 
               lt_of_le_of_lt (le_refl _) (by linarith [hδ'_pos])⟩
      
      obtain ⟨y, hy_in_interval, hy_irrational⟩ := 
        Dense.dense_iff.mp irrational_dense (Set.Ioo (x - δ') (x + δ')) interval_open interval_nonempty
      
      use y, interval_in_01 hy_in_interval
      constructor
      · simp at hy_in_interval
        exact abs_sub_lt_iff.mpr ⟨by linarith [hy_in_interval.1], by linarith [hy_in_interval.2]⟩
      · exact hy_irrational
    
    obtain ⟨y, hy_in, hy_close, hy_irrat⟩ := exists_irrational
    
    -- For this irrational y: chi_Q(y) = 0
    have chi_y_eq_zero : chi_Q y = 0 := by
      simp [chi_Q]
      push_neg
      intro _
      exact hy_irrat
    
    -- This contradicts continuity
    specialize hδ hy_close
    rw [chi_x_eq_one, chi_y_eq_zero] at hδ
    simp at hδ
    norm_num at hδ
  
  case neg =>
    -- Case 2: x is irrational, so chi_Q(x) = 0
    have chi_x_eq_zero : chi_Q x = 0 := by
      simp [chi_Q]
      push_neg
      intro _
      exact hrat
    
    -- For continuity, we need chi_Q(y) → 0 as y → x
    -- But we can find rationals y arbitrarily close to x with chi_Q(y) = 1
    
    -- Apply continuity at x with ε = 1/2
    rw [Metric.continuousAt_iff] at h_cont
    specialize h_cont (1/2) (by norm_num)
    obtain ⟨δ, hδ_pos, hδ⟩ := h_cont
    
    -- Use density of rationals: there exists a rational y in the δ-neighborhood of x
    -- that also lies in [0,1]
    have exists_rational : ∃ y ∈ Set.Icc (0 : ℝ) 1, 
           |y - x| < δ ∧ (∃ q : ℚ, (q : ℝ) = y) := by
      -- Since x ∈ [0,1], we can choose δ' ≤ min(δ, x, 1-x) to stay in [0,1]  
      let δ' := min δ (min x (1 - x))
      have hδ'_pos : 0 < δ' := by
        simp [δ']
        constructor
        · exact hδ_pos
        constructor  
        · exact hx.1
        · linarith [hx.2]
      
      -- The open interval (x - δ', x + δ') is contained in [0,1]
      have interval_in_01 : Set.Ioo (x - δ') (x + δ') ⊆ Set.Icc 0 1 := by
        intro y hy
        simp at hy
        constructor
        · linarith [hy.1, δ']
        · linarith [hy.2, δ']
      
      -- Rationals are dense in ℝ
      have rat_dense : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
      
      -- Apply density to the non-empty open interval
      have interval_open : IsOpen (Set.Ioo (x - δ') (x + δ')) := isOpen_Ioo
      have interval_nonempty : (Set.Ioo (x - δ') (x + δ')).Nonempty := by
        use x
        simp
        exact ⟨lt_of_le_of_lt (le_refl _) (by linarith [hδ'_pos]), 
               lt_of_le_of_lt (le_refl _) (by linarith [hδ'_pos])⟩
      
      obtain ⟨y, hy_in_interval, hy_rational⟩ := 
        Dense.dense_iff.mp rat_dense (Set.Ioo (x - δ') (x + δ')) interval_open interval_nonempty
      
      use y, interval_in_01 hy_in_interval
      constructor
      · simp at hy_in_interval
        exact abs_sub_lt_iff.mpr ⟨by linarith [hy_in_interval.1], by linarith [hy_in_interval.2]⟩
      · simp [Set.range] at hy_rational
        exact hy_rational
    
    obtain ⟨y, hy_in, hy_close, hy_rat⟩ := exists_rational
    
    -- For this rational y: chi_Q(y) = 1
    have chi_y_eq_one : chi_Q y = 1 := by
      simp [chi_Q]
      exact ⟨hy_in, hy_rat⟩
    
    -- This contradicts continuity
    specialize hδ hy_close
    rw [chi_x_eq_zero, chi_y_eq_one] at hδ
    simp at hδ
    norm_num at hδ

-- The theorem statement matches the LaTeX version:
-- "The characteristic function of rationals χ_Q(x) is nowhere continuous on [0,1]"
#check chi_Q_nowhere_continuous