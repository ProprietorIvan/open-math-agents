import OMAReductions.R_mo_509684_R1
import Mathlib

-- Step mo-509684.R1.H1: hypothesis H1 of reduction mo-509684.R1
-- Credit: @ProprietorIvan
-- H1 := ∀ q p : ℕ, q.Prime → p.Prime → q < p →     divisibleCount (q * p) = q * p + 2 - q - ((Nat.digits q p).map (· + 1)).prod

theorem OMA.solution : OMA.R_mo_509684_R1.H1 := by
  intro q p hq hp hqp
  have lucas : ∀ (r : ℕ), r.Prime → ∀ m k : ℕ,
      (¬ r ∣ m.choose k) ↔ (¬ r ∣ (m % r).choose (k % r)) ∧ (¬ r ∣ (m / r).choose (k / r)) := by
    intro r hr m k
    have : Fact r.Prime := ⟨hr⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := k) (p := r)
    rw [h.dvd_iff (dvd_refl r), hr.dvd_mul, not_or]
  have small : ∀ (r : ℕ), r.Prime → ∀ a s : ℕ, a < r → ((¬ r ∣ a.choose s) ↔ s ≤ a) := by
    intro r hr a s har
    constructor
    · intro h
      by_contra hlt
      exact h (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero r)
    · intro hsa hdvd
      have h1 : a.choose s ∣ a.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial hsa, mul_assoc]
        exact dvd_mul_right _ _
      exact absurd ((hr.dvd_factorial).mp (hdvd.trans h1)) (by omega)
  have step : ∀ m : ℕ, 0 < m →
      ((Finset.range (m + 1)).filter (fun j => ¬ q ∣ m.choose j)).card
        = (m % q + 1)
          * ((Finset.range (m / q + 1)).filter (fun j => ¬ q ∣ (m / q).choose j)).card := by
    intro m hm
    have himg : (Finset.range (m + 1)).filter (fun j => ¬ q ∣ m.choose j)
        = ((Finset.range (m % q + 1)) ×ˢ
            ((Finset.range (m / q + 1)).filter (fun j => ¬ q ∣ (m / q).choose j))).image
            (fun x : ℕ × ℕ => q * x.2 + x.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
        Prod.exists]
      constructor
      · rintro ⟨hj, hnd⟩
        rw [lucas q hq m j, small q hq (m % q) (j % q) (Nat.mod_lt _ hq.pos)] at hnd
        obtain ⟨hs, hnd'⟩ := hnd
        refine ⟨j % q, j / q, ⟨Nat.lt_succ_of_le hs, ?_, hnd'⟩, Nat.div_add_mod j q⟩
        by_contra hcon
        exact hnd' (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero q)
      · rintro ⟨s, j', ⟨hs, hj', hnd'⟩, rfl⟩
        have hsq : s < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp hs) (Nat.mod_lt m hq.pos)
        have hmod : (q * j' + s) % q = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsq]
        have hdiv : (q * j' + s) / q = j' := by
          rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt hsq, add_zero]
        refine ⟨?_, ?_⟩
        · have e := Nat.div_add_mod m q
          have h1 : q * j' ≤ q * (m / q) := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp hj')
          omega
        · rw [lucas q hq m (q * j' + s), hmod, hdiv,
            small q hq (m % q) s (Nat.mod_lt _ hq.pos)]
          exact ⟨Nat.lt_succ_iff.mp hs, hnd'⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => q * x.2 + x.1)
        (↑((Finset.range (m % q + 1)) ×ˢ
          ((Finset.range (m / q + 1)).filter (fun j => ¬ q ∣ (m / q).choose j))) :
          Set (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hab hcd
      have haq : a < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp hab.1) (Nat.mod_lt m hq.pos)
      have hcq : c < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp hcd.1) (Nat.mod_lt m hq.pos)
      have h' : q * b + a = q * d + c := h
      have e1 : a = c := by
        calc a = (q * b + a) % q := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt haq]
          _ = (q * d + c) % q := by rw [h']
          _ = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcq]
      have e2 : b = d := by
        calc b = (q * b + a) / q := by
              rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt haq, add_zero]
          _ = (q * d + c) / q := by rw [h']
          _ = d := by rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt hcq, add_zero]
      rw [e1, e2]
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have fine : ∀ m : ℕ, ((Finset.range (m + 1)).filter (fun j => ¬ q ∣ m.choose j)).card
      = ((Nat.digits q m).map (· + 1)).prod := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : (Finset.range (0 + 1)).filter (fun j => ¬ q ∣ Nat.choose 0 j) = {0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hj, -⟩
            omega
          · rintro rfl
            refine ⟨by norm_num, ?_⟩
            rw [Nat.choose_self, Nat.dvd_one]
            exact hq.ne_one
        rw [h0, Nat.digits_zero]
        rfl
      · rw [step m hm, ih (m / q) (Nat.div_lt_self hm hq.one_lt), Nat.digits_def' hq.one_lt hm,
          List.map_cons, List.prod_cons]
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (ne_of_lt hqp)
  have hnpos : 0 < q * p := Nat.mul_pos hq.pos hp.pos
  have hA : ∀ k : ℕ, (¬ p ∣ (q * p).choose k) ↔ (k % p ≤ 0 ∧ k / p ≤ q) := by
    intro k
    rw [lucas p hp (q * p) k, Nat.mul_mod_left, Nat.mul_div_cancel q hp.pos,
      small p hp 0 (k % p) hp.pos, small p hp q (k / p) hqp]
  have hB : ∀ k : ℕ, (¬ q ∣ (q * p).choose k) ↔ (k % q ≤ 0 ∧ ¬ q ∣ p.choose (k / q)) := by
    intro k
    rw [lucas q hq (q * p) k, Nat.mul_mod_right, Nat.mul_div_cancel_left p hq.pos,
      small q hq 0 (k % q) hq.pos]
  have cardA : ((Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)).card
      = q + 1 := by
    have himg : (Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)
        = (Finset.range (q + 1)).image (fun j => p * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hnd⟩
        rw [hA k] at hnd
        have e := Nat.div_add_mod k p
        exact ⟨k / p, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ?_⟩
        · have h1 : p * j ≤ p * q := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hj)
          have h2 : p * q = q * p := Nat.mul_comm p q
          omega
        · rw [hA (p * j), Nat.mul_mod_right, Nat.mul_div_cancel_left j hp.pos]
          exact ⟨le_refl 0, Nat.lt_succ_iff.mp hj⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.card_range]
  have cardB : ((Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)).card
      = ((Nat.digits q p).map (· + 1)).prod := by
    have himg : (Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)
        = ((Finset.range (p + 1)).filter (fun j => ¬ q ∣ p.choose j)).image (fun j => q * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hnd⟩
        rw [hB k] at hnd
        obtain ⟨hk0, hnd'⟩ := hnd
        have e := Nat.div_add_mod k q
        refine ⟨k / q, ⟨?_, hnd'⟩, by omega⟩
        by_contra hcon
        exact hnd' (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero q)
      · rintro ⟨j, ⟨hj, hnd'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have h1 : q * j ≤ q * p := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp hj)
          omega
        · rw [hB (q * j), Nat.mul_mod_right, Nat.mul_div_cancel_left j hq.pos]
          exact ⟨le_refl 0, hnd'⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hq.pos h),
      fine p]
  have cardAB : (((Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∩
      ((Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k))).card = 2 := by
    have hpair : ((Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∩
        ((Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)) = {0, q * p} := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk, hndp⟩, ⟨-, hndq⟩⟩
        rw [hA k] at hndp
        rw [hB k] at hndq
        have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        have hqk : q ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hqk hpk
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · left
          rw [ht, mul_zero]
        · right
          have h1 : q * p * 1 ≤ q * p * t := Nat.mul_le_mul_left (q * p) htpos
          rw [mul_one] at h1
          omega
      · rintro (rfl | rfl)
        · refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
          · rw [Nat.choose_zero_right, Nat.dvd_one]
            exact hp.ne_one
          · rw [Nat.choose_zero_right, Nat.dvd_one]
            exact hq.ne_one
        · refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
          · rw [Nat.choose_self, Nat.dvd_one]
            exact hp.ne_one
          · rw [Nat.choose_self, Nat.dvd_one]
            exact hq.ne_one
    rw [hpair, Finset.card_pair (Nat.ne_of_lt hnpos)]
  have hU : (Finset.range (q * p + 1)).filter (fun k => ¬ q * p ∣ (q * p).choose k)
      = ((Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∪
        ((Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun k _ => ?_
    constructor
    · intro h
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact h (hcop.mul_dvd_of_dvd_of_dvd hcon.2 hcon.1)
    · rintro (h | h) hd
      · exact h ((dvd_mul_left p q).trans hd)
      · exact h ((dvd_mul_right q p).trans hd)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (q * p + 1)) (p := fun k => q * p ∣ (q * p).choose k)
  have hie := Finset.card_union_add_card_inter
    ((Finset.range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k))
    ((Finset.range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k))
  rw [hU] at hsplit
  rw [cardA, cardB, cardAB] at hie
  rw [Finset.card_range] at hsplit
  show ((Finset.range (q * p + 1)).filter (fun k => q * p ∣ (q * p).choose k)).card = _
  omega

