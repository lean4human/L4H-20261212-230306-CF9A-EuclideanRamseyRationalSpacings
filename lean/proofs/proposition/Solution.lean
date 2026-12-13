import Target

theorem Ramsey.represent {a b : ℕ} (hb : 0 < b) (hab : a.Coprime b) (N : ℤ) :
    ∃ k : Fin b, ∃ m : ℤ, (a : ℤ) * k.val - (b : ℤ) * m = N := by
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hbez
  let j := N * a.gcdA b
  let m := -(N * a.gcdB b) - (j / (b : ℤ)) * a
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hmod_nonneg : 0 ≤ j % (b : ℤ) := Int.emod_nonneg _ hb'.ne'
  have hmod_lt : j % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos _ hb'
  let k : Fin b := ⟨(j % (b : ℤ)).toNat, by omega⟩
  refine ⟨k, m, ?_⟩
  have hk : (k.val : ℤ) = j % (b : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hmod := Int.emod_add_mul_ediv j (b : ℤ)
  rw [hk]
  dsimp only [m, j] at hmod ⊢
  norm_num at hbez
  linear_combination -N * hbez + (a : ℤ) * hmod

theorem wishpool_solution : wishpool_target_prop := by
  intro T A B c d a b hA hAB hB hcd ha hb hab
  dsimp
  have hT : 0 < T := hA.trans (hAB.trans_lt hB)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let L := ((b : ℝ) * c - (a : ℝ) * B) / T
  let H := ((b : ℝ) * d - (a : ℝ) * A) / T
  change (_ ↔ ⌈L⌉ ≤ ⌊H⌋) ∧ _
  have criterion :
      (∃ k : Fin b, ∃ r ∈ Set.Icc A B,
        ramseyCongruentToInterval T ((a : ℝ) / b * (T * k.val + r)) (Set.Icc c d)) ↔
      ⌈L⌉ ≤ ⌊H⌋ := by
    constructor
    · rintro ⟨k, r, hr, x, hx, m, hm⟩
      let N : ℤ := (a : ℤ) * k.val - (b : ℤ) * m
      have hprod : (b : ℝ) * x = (a : ℝ) * r + (N : ℝ) * T := by
        have he := congrArg (fun y : ℝ => y * (b : ℝ)) hm
        field_simp [hb'.ne'] at he
        unfold N
        push_cast
        linear_combination -he
      have hL : L ≤ (N : ℝ) := by
        apply (div_le_iff₀ hT).mpr
        linarith only [hprod, mul_le_mul_of_nonneg_left hx.1 hb'.le,
          mul_le_mul_of_nonneg_left hr.2 ha'.le]
      have hH : (N : ℝ) ≤ H := by
        apply (le_div_iff₀ hT).mpr
        linarith only [hprod, mul_le_mul_of_nonneg_left hx.2 hb'.le,
          mul_le_mul_of_nonneg_left hr.1 ha'.le]
      exact (Int.ceil_le.mpr hL).trans (Int.le_floor.mpr hH)
    · intro h
      let N : ℤ := ⌈L⌉
      have hL : L ≤ (N : ℝ) := Int.le_ceil _
      have hH : (N : ℝ) ≤ H := Int.le_floor.mp h
      obtain ⟨k, m, hk⟩ := Ramsey.represent hb hab N
      have hk' : (a : ℝ) * k.val - (b : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast hk
      let r := max A (((b : ℝ) * c - (N : ℝ) * T) / a)
      have hrA : A ≤ r := le_max_left _ _
      have hrB : r ≤ B := by
        refine max_le hAB ((div_le_iff₀ ha').mpr ?_)
        have hL' := (div_le_iff₀ hT).mp hL
        linarith only [hL']
      have hc' : (b : ℝ) * c ≤ (a : ℝ) * r + (N : ℝ) * T := by
        have hr := (div_le_iff₀ ha').mp (le_max_right A (((b : ℝ) * c - (N : ℝ) * T) / a))
        change _ ≤ r * (a : ℝ) at hr
        linarith only [hr]
      have hd' : (a : ℝ) * r + (N : ℝ) * T ≤ (b : ℝ) * d := by
        have hH' := (le_div_iff₀ hT).mp hH
        have har : r ≤ ((b : ℝ) * d - (N : ℝ) * T) / a := by
          refine max_le ((le_div_iff₀ ha').mpr ?_) (div_le_div_of_nonneg_right ?_ ha'.le)
          · linarith only [hH']
          · linarith only [mul_le_mul_of_nonneg_left hcd hb'.le]
        have hr := (le_div_iff₀ ha').mp har
        linarith only [hr]
      let x := ((a : ℝ) * r + (N : ℝ) * T) / b
      have hcx : c ≤ x := (le_div_iff₀ hb').mpr (by linarith only [hc'])
      have hxd : x ≤ d := (div_le_iff₀ hb').mpr (by linarith only [hd'])
      refine ⟨k, r, ⟨hrA, hrB⟩, x, ⟨hcx, hxd⟩, m, ?_⟩
      dsimp [x]
      field_simp [hb'.ne']
      linear_combination T * hk'
  refine ⟨criterion, fun width => criterion.mpr (Int.le_floor.mpr ?_)⟩
  change (⌈L⌉ : ℝ) ≤ H
  have ht : L + 1 ≤ H := by
    apply (le_div_iff₀ hT).mpr
    change (((b : ℝ) * c - (a : ℝ) * B) / T + 1) * T ≤ _
    field_simp [hT.ne']
    nlinarith only [width, hT]
  exact (Int.ceil_lt_add_one L).le.trans ht
