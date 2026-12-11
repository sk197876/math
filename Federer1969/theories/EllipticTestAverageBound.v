(** Federer (1969), 5.2.2, p. 533. A nonnegative unit-mass
    test in a small ball bounds the value of an approximating
    function at the centre from its test integrals and its
    oscillation on the support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealMetricBackground MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_positive_test_average_bound]: supporting
    the boundedness of g_n(b) in Federer 5.2.2, p. 533.
    Integrating the oscillation against the unit-mass test
    gives the bound directly. *)
Lemma elliptic_positive_test_average_bound (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (phi g : X -> R) (b : X) (M v : R) :
  (forall x, 0 <= phi x) ->
  0 <= M ->
  (forall x, phi x != 0 -> `|g x-g b| <= M) ->
  is_measure_integral mu (real_total_integrand phi) (1 : R)%:E ->
  is_measure_integral mu (real_total_integrand (fun x => g x*phi x)) v%:E ->
  `|v-g b| <= M.
Proof.
move=> hPhi hM hOsc hUnit hValue.
have hCentre := @real_total_integral_scale R X mu hm phi 1 (g b) hUnit.
have hMajorant := @real_total_integral_scale R X mu hm phi 1 M hUnit.
rewrite !mulr1 in hCentre hMajorant.
pose u x := g x*phi x-g b*phi x.
have hDifference := @real_total_integral_subtract R X mu hm
  (fun x => g x*phi x) (fun x => g b*phi x) v (g b) hValue hCentre.
have hDomination x : `|u x| <= M*phi x.
  rewrite /u -mulrBl normrM (ger0_norm (hPhi x)).
  case: (eqVneq (phi x) 0)=> [->|hx]; first by rewrite !mulr0.
  exact: (ler_wpM2r (hPhi x) (hOsc x hx)).
have [w [hw hBound]] := @real_total_dominated_integral R X mu hm
  u (fun x => M*phi x) M hDifference.1 hMajorant hDomination.
have he := congr1 (@fine R) (measure_integral_unique hDifference hw).
change (v-g b = w) in he.
by rewrite -he in hBound.
Qed.

(** Source for [elliptic_convergent_test_values_bounded]:
    supporting boundedness of the test values in the proof
    of Federer 5.2.2, p. 533. Include the finite initial
    segment before the sequence enters a unit ball. *)
Lemma elliptic_convergent_test_values_bounded (R : realType)
    (a : nat -> real_line_metric R) (v : real_line_metric R) :
  a @ \oo --> v -> exists C : R, 0 <= C /\ forall i, `|a i| <= C.
Proof.
move=> hCvg.
have hb := @nbhsx_ballx R (real_line_metric R) v 1 ltr01.
have [N _ hN] := hCvg _ hb.
pose prefix := \sum_(i < N) `|a (val i)|.
have hPrefix : 0 <= prefix by apply: sumr_ge0=> i _; exact: normr_ge0.
pose C := `|v|+1+prefix.
have hV : 0 <= `|v|+1 := addr_ge0 (normr_ge0 _) ler01.
exists C; split; first exact: addr_ge0 hV hPrefix.
move=> i; case: (ltnP i N)=> hi.
- pose j : 'I_N := Ordinal hi.
  have hInit : `|a i| <= prefix.
    rewrite /prefix (bigD1 j) //=.
    rewrite lerDl; apply: sumr_ge0=> k _; exact: normr_ge0.
  have hCP : prefix <= C by rewrite /C lerDr.
  exact: (le_trans hInit hCP).
- have hClose := hN i hi.
  rewrite real_line_ball_distance in hClose.
  have hTriangle := ler_normD (a i - v) v.
  have hSwap := normrN (v - a i).
  rewrite opprB in hSwap.
  rewrite subrK hSwap in hTriangle.
  have hBound := lerD (ltW hClose) (lexx `|v|).
  apply: le_trans hTriangle _.
  apply: (le_trans hBound).
  by rewrite [1+`|v|]addrC /C lerDl.
Qed.
