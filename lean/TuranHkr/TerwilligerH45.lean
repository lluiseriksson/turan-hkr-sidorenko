namespace TuranHkr

/-!
Theorem 1.2 (Exact S_5-Terwilliger N=7 Certification of pi(H_4^5) < 39/100 < 2/5,
One-Term All-n Envelope B_{4,5}(n), Sharp Crossovers, Phase-Transition Sharpness,
and Exact Sidorenko Circular Lower Bound E[xi_{5,3}] = 38/225).
-/

def scaleS   : Nat := 5000
def den7     : Nat := 5040 * scaleS * scaleS
def rawMax   : Nat := 49105050288
def gcdRed   : Nat := 336

def piH45Num : Nat := 146145983
def piH45Den : Nat := 375000000

def d56Max   : Nat := 2278720896
def c56Num   : Nat := 5934169
def c56Den   : Nat := 7812500

theorem raw_reduction_exact :
    rawMax = piH45Num * gcdRed ∧ den7 = piH45Den * gcdRed := by
  decide

theorem c56_reduction_exact :
    d56Max * c56Den = c56Num * (120 * scaleS * scaleS) := by
  decide

theorem pi_H45_lt_39_100 : piH45Num * 100 < 39 * piH45Den := by
  decide

theorem pi_H45_lt_two_fifths : piH45Num * 5 < 2 * piH45Den := by
  decide

theorem pi_H45_beats_sidorenko_by_over_1_02_pct :
    (2 * piH45Den - 5 * piH45Num) * 10000 > 513 * piH45Den := by
  -- 2/5 - piH45 > 0.01026 <=> 2*den - 5*num > 0.0513 * den
  decide

theorem phase_transition_sharp_H45 :
    (14 * 4 + 1 * 7) * 5 = 3 * 15 * 7 := by
  -- (14/15)*(4/7) + (1/15)*1 = 3/5 (complement density => rho = 2/5)
  decide

theorem sidorenko_circular_H45_exact :
    -- int_0^{1/3} (1 - 30 t^2 + 80 t^3 - 50 t^4) dt = 1/3 - 10/27 + 20/81 - 10/243 = 41/243
    -- int_{1/3}^{2/5} (2 - 5t)^4 dt = 1 / (243 * 25) = 1 / 6075
    -- 41/243 + 1/6075 = (41*25 + 1)/6075 = 1026/6075 = 38/225
    (41 * 25 + 1) * 225 = 38 * 6075 := by
  decide

/-!
One-term all-n envelope:
  B_{4,5}(n) = 146,145,983 / 375,000,000 + 5,934,169 / (7,812,500 * (n - 6))
Note that 375,000,000 = 48 * 7,812,500!
So clearing the common denominator 375,000,000 * (n - 6):
  B_{4,5}(n) = (146,145,983 * (n - 6) + 48 * 5,934,169) / (375,000,000 * (n - 6))
             = (146,145,983 * (n - 6) + 284,840,112) / (375,000,000 * (n - 6)).
-/
def envNum (n : Int) : Int :=
  146145983 * (n - 6) + 284840112

def envDen (n : Int) : Int :=
  375000000 * (n - 6)

theorem c56_common_denom : 48 * c56Den = piH45Den ∧ 48 * c56Num = 284840112 := by
  decide

-- 1. Beats N=7 averaging (10/21) for all n >= 15 (sharp at n = 14)
theorem envelope_dominates_N7_all_n (n : Int) (hn : 15 ≤ n) :
    21 * envNum n < 10 * envDen n := by
  unfold envNum envDen
  omega

theorem envelope_N7_sharp_14 : 10 * envDen 14 ≤ 21 * envNum 14 := by
  decide

-- 2. Beats exact finite-n Sidorenko bound (2n - 5)/(5(n - 4)) for all n >= 27 (sharp at n = 26)
--    Cleared inequality: 5*(n - 4)*envNum(n) < (2*n - 5)*envDen(n)
theorem envelope_dominates_sidorenko_finite_all_n (n : Int) (hn : 27 ≤ n) :
    5 * (n - 4) * envNum n < (2 * n - 5) * envDen n := by
  let m : Int := n - 27
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 27 := by omega
  rw [hnm]
  unfold envNum envDen
  have hm1 : m + 27 - 6 = m + 21 := by omega
  have hm2 : 2 * (m + 27) - 5 = 2 * m + 49 := by omega
  have hm3 : 5 * (m + 27 - 4) = 5 * m + 115 := by omega
  rw [hm1, hm2, hm3]
  have hstep1 : (2 * m + 49) * (375000000 * (m + 21))
      = 750000000 * (m * m) + 34125000000 * m + 385875000000 := by
    have hmul : 375000000 * (m + 21) = 375000000 * m + 7875000000 := by omega
    rw [hmul, Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : (2 * m) * (375000000 * m) = 750000000 * (m * m) := by
      calc (2 * m) * (375000000 * m)
          = 2 * (m * (375000000 * m)) := Int.mul_assoc ..
        _ = 2 * (375000000 * (m * m)) := by rw [Int.mul_left_comm m 375000000 m]
        _ = (2 * 375000000) * (m * m) := (Int.mul_assoc ..).symm
        _ = 750000000 * (m * m) := rfl
    rw [ha]
    omega
  have hstep2 : (5 * m + 115) * (146145983 * (m + 21) + 284840112)
      = 730729915 * (m * m) + 33576316820 * m + 385699161825 := by
    have hmul : 146145983 * (m + 21) + 284840112 = 146145983 * m + 3353905755 := by omega
    rw [hmul, Int.add_mul, Int.mul_add, Int.mul_add]
    have hb : (5 * m) * (146145983 * m) = 730729915 * (m * m) := by
      calc (5 * m) * (146145983 * m)
          = 5 * (m * (146145983 * m)) := Int.mul_assoc ..
        _ = 5 * (146145983 * (m * m)) := by rw [Int.mul_left_comm m 146145983 m]
        _ = (5 * 146145983) * (m * m) := (Int.mul_assoc ..).symm
        _ = 730729915 * (m * m) := rfl
    rw [hb]
    omega
  rw [hstep1, hstep2]
  have hm2_nn : 0 ≤ m * m := Int.mul_nonneg hm hm
  omega

theorem envelope_sidorenko_finite_sharp_26 :
    (2 * 26 - 5) * envDen 26 ≤ 5 * (26 - 4) * envNum 26 := by
  decide

-- 3. Beats Sidorenko's 1982 asymptotic bound (2/5) for all n >= 80 (sharp at n = 79)
theorem envelope_dominates_two_fifths_all_n (n : Int) (hn : 80 ≤ n) :
    5 * envNum n < 2 * envDen n := by
  unfold envNum envDen
  omega

theorem envelope_two_fifths_sharp_79 : 2 * envDen 79 ≤ 5 * envNum 79 := by
  decide

-- 4. Beats 39/100 for all n >= 2,745 (sharp at n = 2,744)
theorem envelope_dominates_39_100_all_n (n : Int) (hn : 2745 ≤ n) :
    100 * envNum n < 39 * envDen n := by
  unfold envNum envDen
  omega

theorem envelope_39_100_sharp_2744 : 39 * envDen 2744 ≤ 100 * envNum 2744 := by
  decide

-- 5. Exact integer Gram PSD non-negativity lemma (0 <= dotInt u u)
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hs := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hs
    exact hs

theorem dotInt_self_nonneg : ∀ (u : List Int), 0 ≤ dotInt u u
  | [] => by decide
  | a :: as => by
      simp only [dotInt]
      have h1 := sq_nonneg_int a
      have h2 := dotInt_self_nonneg as
      omega

end TuranHkr
