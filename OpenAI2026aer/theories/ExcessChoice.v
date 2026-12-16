(** OpenAI (2026), Lemmas 5.1 and 5.2.
    The cost of the sets of large tilt and large count. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates ExcessParameters ExcessStartRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessChoice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (m : nat) (k B v J N c : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation U := ((64:R)^+m).
Local Notation l := ((16:R)*1).
Local Notation loss a := (2*U*(M*a)).

(** Source for [aer_excess_choice]: blueprint ex:new-path and
    eq:ex:bottom-density. The threshold is chosen before
    the bottom scale and before the contact probability. *)
Theorem aer_excess_choice (q : nat) :
    (0 < q)%N -> 0 < B -> 0 < v -> 0 < c ->
    exists T0 : R, 1 < T0 /\ forall T, T0 <= T ->
    let F := rate q T in
    let eta := E (-(2*F)) in
    let rho := @aer_excess_roof R T F in
    let d := E (-T) in
    let delta := E (-(F^+2)) in
    0 < eta <= 1 /\ 0 < rho <= 1 /\
    (rho^+m)^-1*N*d < delta /\ rho <= c*eta^+2/T^+2 /\
    (2+l^+m)*eta*d < E (-F)*d /\
    exists a : R, [ /\ 0 < a, M*a <= 1, (M*a)*K <= 1,
      0 < loss a & J*loss a <= eta /\ 2*delta <= B*a*v ].
Proof.
move=> qp bp vp cp.
pose s := 2/(B*v).
have sp : 0 < s := divr_gt0 (ltr0n R 2) (mulr_gt0 bp vp).
pose H := Num.max (16*(m%:R+1)) (Num.max (M*s) (Num.max (M*s*K)
  (Num.max (J*loss s) (Num.max (2+l^+m) (Num.max (c^-1) N))))).
have [T0 [t0 large]] := @aer_excess_parameters_large R q H qp.
exists T0; split=> // T tt F eta rho d delta.
have [t1 h low high up] := large T tt.
rewrite /H !ge_max in high.
move/andP: high=> [dim /andP[d1 /andP[d2 /andP[d3 /andP[d4 /andP[d5 d6]]]]]].
have fp : 4 <= F := le_trans h low.
have [ep rp bound /andP[left _]] := @aer_excess_roof_range R T F t1 fp low c cp d5.
split=> //; split=> //.
split; first exact (@aer_excess_strict_top R T F m N fp dim up left d6).
split=> //; split; first exact (@aer_excess_reserved_mass R T F _ d4).
have ap : 0 < s*delta := mulr_gt0 sp (real_exponential_positive laws _).
have mp := exprn_gt0 m (ltac:(by rewrite ltr0n) : (0:R) < 2).
exists (s*delta); split; first exact ap.
- rewrite mulrA.
  exact (le_trans (@aer_excess_threshold_loss R F _ fp d1) (andP ep).2).
- have eqn : M*(s*delta)*K = M*s*K*delta by ring.
  rewrite eqn.
  exact (le_trans (@aer_excess_threshold_loss R F _ fp d2) (andP ep).2).
- exact (mulr_gt0 (mulr_gt0 (ltr0n R 2) (exprn_gt0 m (ltr0n R 64)))
    (mulr_gt0 mp ap)).
split.
- have same : J*loss (s*delta) = (J*loss s)*delta by ring.
  rewrite same; exact (@aer_excess_threshold_loss R F _ fp d3).
have id : B*(s*delta)*v = s*(B*v)*delta by ring.
by rewrite id /s divfK ?(gt_eqF (mulr_gt0 bp vp)).
Qed.
End ExcessChoice.
