import OMAReductions.R_oeis_a308394_R1_H2_R1_H1_R1

-- Step oeis-a308394.R1.H2.R1.H1.R1.H1
-- Credit: @meat-daemon-404
-- Source: https://oeis.org/A308394
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33f0954e39ce2814e11e4407cfb095d263827bb4/reductions/oeis-a308394.R1.H2.R1.H1.R1.lean
-- Credit: @kimihiro64 for the exponent-eight argument including divis_root and the lift modulo p^4.
-- The statement was formalized by @luciusacarr.
-- For exponent ten the cubic bound q < p^3 no longer holds. Combining
-- the tests modulo 8 and 3 gives p ≥ 49, so 10q < p^4 still leaves room
-- for the signed lift. This proves only the (10,3) case.

private theorem prime_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (h : p^10+q=q^3+p) : 49 ≤ p := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have ho' := hq.eq_two_or_odd.resolve_left (by omega)
  have hpop : p % 2 = 1 := ho
  have hqop : q % 2 = 1 := ho'
  have table : ∀ u v : ZMod 8, u.val % 2 = 1 → v.val % 2 = 1 →
      u^10+v=v^3+u → u.val=1 := by decide
  have he : (p : ZMod 8)^10+(q : ZMod 8)=(q : ZMod 8)^3+(p : ZMod 8) := by
    have hh := congrArg (fun m : ℕ => (m : ZMod 8)) h
    push_cast at hh
    exact hh
  have ht := table (p : ZMod 8) (q : ZMod 8)
    (by rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hpop)
    (by rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hqop) he
  rw [ZMod.val_natCast] at ht
  by_contra! ht'
  have mod3 : ∀ u v : ZMod 3, u^10+v=v^3+u → u.val ≠ 2 := by decide
  have h3 := congrArg (fun m : ℕ => (m : ZMod 3)) h
  push_cast at h3
  have ht3 := mod3 (p : ZMod 3) (q : ZMod 3) h3
  rw [ZMod.val_natCast] at ht3
  have small : p = 9 ∨ p = 25 ∨ p = 33 := by omega
  rcases small with rfl | rfl | rfl
  · exact (by decide : ¬ Nat.Prime 9) hp
  · exact (by decide : ¬ Nat.Prime 25) hp
  · exact (by decide : ¬ Nat.Prime 33) hp

private theorem q_bound {P Q : ℤ} (hp : 49 ≤ P) (hpq : P < Q)
    (h : P^10+Q=Q^3+P) : 10*Q < P^4 := by
  have hQ : 2*Q ≤ Q^3 := by
    have h2 : 2 ≤ Q^2 := by nlinarith [sq_nonneg (Q-1)]
    nlinarith only [mul_nonneg (by omega : 0 ≤ Q) (sub_nonneg.mpr h2)]
  have hu : Q^3 ≤ 2*P^10 := by linarith
  have hl : 2000*P^10 < P^12 := by
    have h2 : 2000 < P^2 := by nlinarith [sq_nonneg (P-49)]
    have hp0 : 0 < P := by omega
    nlinarith only [mul_pos (sub_pos.mpr h2) (show 0 < P^10 by positivity)]
  by_contra! hle
  have hcube := pow_le_pow_left₀ (show 0 ≤ P^4 by positivity) hle 3
  nlinarith only [hcube, hu, hl]

private theorem divis_root (P e : ℤ) (hs : e=1 ∨ e= -1) :
    let T := 8*e-4*P-3*e*P^2-4*P^3
    P^4 ∣ T^3-64*T+512*P := by
  dsimp
  rcases hs with rfl | rfl
  · refine ⟨840 + 276*P + 69*P^2 - 300*P^3 - 144*P^4 - 64*P^5, ?_⟩
    ring
  · refine ⟨-840 + 276*P - 69*P^2 - 300*P^3 + 144*P^4 - 64*P^5, ?_⟩
    ring

theorem OMA.solution : OMA.R_oeis_a308394_R1_H2_R1_H1_R1.H1 := by
  intro p q hp hq hp2 hpq h
  letI : Fact p.Prime := ⟨hp⟩
  have hp49 := prime_lower hp hq hp2 hpq h
  have hp49z : (49:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp49
  have hpqz : (p:ℤ) < (q:ℤ) := by exact_mod_cast hpq
  have hz : (p:ℤ)^10+(q:ℤ)=(q:ℤ)^3+(p:ℤ) := by exact_mod_cast h
  have hq4 := q_bound hp49z hpqz hz
  have hp0 : (0:ℤ) < p := by omega
  have hq0 : (0:ℤ) < q := by omega
  have heq : (p:ZMod p)^10+(q:ZMod p)=(q:ZMod p)^3+(p:ZMod p) := by
    have hh := congrArg (fun m : ℕ => (m : ZMod p)) h
    push_cast at hh
    exact hh
  have hpz : (p:ZMod p)=0 := ZMod.natCast_self p
  rw [hpz] at heq
  norm_num at heq
  have hqz : (q:ZMod p) ≠ 0 := by
    intro he
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp he))
  have hr : (q:ZMod p)*(((q:ZMod p)-1)*((q:ZMod p)+1))=0 := by linear_combination -heq
  obtain ⟨e,he,hr⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (q:ZMod p)=(e:ZMod p) := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hqz) with ha | hb
    · exact ⟨1,Or.inl rfl,by simpa using sub_eq_zero.mp ha⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      push_cast
      linear_combination hb
  let X : ℤ := 8*(q:ℤ)
  let T : ℤ := 8*e-4*(p:ℤ)-3*e*(p:ℤ)^2-4*(p:ℤ)^3
  let D : ℤ := X^2+X*T+T^2-64
  have hT : ((p:ℤ)^4) ∣ T^3-64*T+512*(p:ℤ) := divis_root _ _ he
  have hX : ((p:ℤ)^4) ∣ X^3-64*X+512*(p:ℤ) := by
    refine ⟨512*(p:ℤ)^6, ?_⟩
    dsimp [X]
    linear_combination -512*hz
  have hfactor : (X-T)*D =
      (X^3-64*X+512*(p:ℤ))-(T^3-64*T+512*(p:ℤ)) := by
    dsimp only [D]
    ring
  have hprod : ((p:ℤ)^4) ∣ (X-T)*D := by
    rw [hfactor]
    exact dvd_sub hX hT
  have hXz : (X:ZMod p)=8*(e:ZMod p) := by
    dsimp [X]
    push_cast
    rw [hr]
  have hTz : (T:ZMod p)=8*(e:ZMod p) := by
    dsimp [T]
    push_cast
    simp
  have hDz : (D:ZMod p)=128 := by
    dsimp [D]
    push_cast
    rw [hXz,hTz]
    rcases he with rfl | rfl <;> norm_num
  have h2z : (2:ZMod p)≠0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hDn : ¬ p ∣ D.natAbs := by
    intro hd
    have hd' : (p:ℤ)∣D := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hd'
    rw [hDz,show (128:ZMod p)=(2:ZMod p)^7 by norm_num] at h0
    exact pow_ne_zero _ h2z h0
  have hcop := (Nat.coprime_pow_left_iff (by decide : 0<4) p D.natAbs).mpr
    ((hp.coprime_iff_not_dvd).mpr hDn)
  have hprodn : p^4 ∣ (X-T).natAbs * D.natAbs := by
    rw [←Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast Int.dvd_natAbs.mpr hprod)
  have hpart : p^4 ∣ (X-T).natAbs := hcop.dvd_mul_right.mp hprodn
  have hpartz : (p:ℤ)^4 ∣ X-T := Int.dvd_natAbs.mp (by exact_mod_cast hpart)
  have hp2z : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith only [mul_nonneg (show 0≤(p:ℤ)-1 by omega) hp0.le]
  have hp8z : (8:ℤ) ≤ (p:ℤ)^2 := by omega
  have hp3z : 3*(p:ℤ)^2 ≤ (p:ℤ)^3 := by
    nlinarith only [mul_nonneg (show 0≤(p:ℤ)-3 by omega) (sq_nonneg (p:ℤ))]
  have hp4z : 49*(p:ℤ)^3 ≤ (p:ℤ)^4 := by
    nlinarith only [mul_nonneg (show 0≤(p:ℤ)-49 by omega) (show 0≤(p:ℤ)^3 by positivity)]
  have hTneg : T<0 := by
    dsimp [T]
    rcases he with rfl | rfl <;>
      nlinarith only [hp49z,hp2z,hp8z,hp3z]
  have hTlow : -8*(p:ℤ)^3 ≤ T := by
    dsimp [T]
    rcases he with rfl | rfl <;>
      nlinarith only [hp0,hp2z,hp8z,hp3z]
  have hDpos : 0<X-T := by dsimp [X]; linarith
  have hDsmall : X-T<(p:ℤ)^4 := by dsimp [X]; linarith
  exact (not_le_of_gt hDsmall) (Int.le_of_dvd hDpos hpartz)

