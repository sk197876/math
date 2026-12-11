(** Gilbarg and Trudinger (2001), Problem 5.4, as used in Lemma
    7.24, p. 169. A bounded sequence at a finite conjugate pair
    has a weak cluster field of the same norm bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import DaniellSpaceCompactness MeasureUP MeasureIntegralUP
  SummableRealFunctionUP CountablyMeasurableUP LpConjugatePair MonotoneDaniellIntegralUP ExtendedRealOrderLimit
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpClosure
  TotalScalarPairingValue TotalScalarPairing TotalLpPairingLinear TotalLpPairingBound
  FunctionLatticeSeminormUP FunctionOperatorSeminorm
  LpLinearFunctionalRepresentation LpFunctionalDensityUP.
From GT2001 Require Import WeakLpFunctionalCompact.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakCluster.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables p q : R.
Local Notation L := (total_scalar_lp mu q%:E).
Local Notation N := (finite_total_scalar_lp_norm mu q%:E).
Local Notation Lp := (total_scalar_lp mu p%:E).
Local Notation Np := (finite_total_scalar_lp_norm mu p%:E).
Local Notation P := (prod_topology (fun _ : X -> R => R)).
Local Notation Int f g a := (is_measure_integral mu (real_total_integrand (fun x => f x*g x)) a%:E).

Theorem gt_5_4_bounded_lp_sequence_weak_cluster (v : nat -> X -> R) (K : R) :
  is_lp_conjugate_pair q%:E p%:E -> 0 <= K ->
  (forall n, Lp (v n) /\ Np (v n) <= K) ->
  exists w : X -> R, Lp w /\ Np w <= K /\
    forall (n0 : nat) (F : seq (X -> R)) (epsilon : R),
      (forall f, f \in F -> L f) -> 0 < epsilon ->
      exists n, (n0 <= n)%N /\ forall f, f \in F -> exists a b : R,
        Int f (v n) a /\ Int f w b /\ `|a-b| < epsilon.
Proof.
move=> hpq hK hv.
pose B f := if pselect (L f) then K*N f else 0.
pose u (n : nat) : P := fun f => if pselect (L f) then total_scalar_pairing mu f (v n) else 0.
pose Q := @gt_5_4_bounded_linear_evaluations R X L B.
have hu n : Q (u n).
  have [hLn hNn] := hv n.
  have hLinear := @total_lp_pairing_linear R X mu hm q%:E p%:E (v n) hpq hLn.
  have hOn f : L f -> u n f = total_scalar_pairing mu f (v n) by rewrite /u; case: pselect.
  split.
  - split.
    + move=> f g hf hg.
      have hFg := @total_scalar_lp_add R X mu hm q%:E f g hf hg.
      by rewrite !hOn // (hLinear.1 f g hf hg).
    move=> c f hf.
    have hCf := @total_scalar_lp_scale R X mu hm q%:E c f hf.
    by rewrite !hOn // (hLinear.2 c f hf).
  move=> f; rewrite /u /B; case: pselect=> hf; last by rewrite normr0.
  have hF := (@total_lp_pairing_specification_and_bound R X mu hm q%:E p%:E f (v n) hpq hf hLn).2.
  apply: le_trans hF _.
  have hN0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm q%:E) hf.
  by rewrite mulrC; exact: (@ler_wpM2r R (N f) hN0 _ _ hNn).
have hComp := @gt_5_4_bounded_linear_evaluations_compact R X L B.
pose V : set_system P := u @ eventually.
have hFilter : ProperFilter V by exact: fmap_proper_filter.
have hV : V Q.
  change (eventually [set n | Q (u n)]); exists 0%N=> // n _; exact: hu.
have [A [[hAL hAB] hCluster]] := hComp V hFilter hV.
have hBound f : L f -> `|A f| <= K*N f.
  move=> hf; have h := hAB f.
  by move: h; rewrite /B; case: pselect.
have hOp := @function_operator_seminorm_least_bound R X L A N K hK hBound.
have hFinite := le_lt_trans hOp (ltry K).
have hPCount : (p%:E=+oo)%E -> measure_countably_measurable mu setT by [].
have hQCont : (q%:E=+oo)%E -> forall f g, (forall n, L (f n)) -> L g ->
    real_functions_increase_to f g -> extended_order_limit (fun n => (A (f n))%:E) (A g)%:E by [].
have [_ [w [hW [hWN _]]]] := @lp_linear_functional_representation R X mu hm q%:E p%:E
  A hpq hAL hFinite hPCount hQCont.
have hNorm : Np w <= K.
  move: hOp; by rewrite -hWN -(@finite_total_scalar_lp_norm_exact R X mu hm p%:E w hW.1) lee_fin.
exists w; split; first exact: hW.1.
split=> // n0 F eps hTest he.
pose G : set P := [set C | forall f, f \in F -> `|C f-A f| < eps].
have hG : nbhs A G.
  exact: (@product_coordinate_nbhs R [the eqType of (X -> R)] A F eps he).
pose J : set P := [set C | exists n, (n0 <= n)%N /\ C=u n].
have hJ : V J.
  change (eventually [set n | J (u n)]); exists n0=> // n hn; exists n; by split.
have [C [[n [hn hC]] hCG]] := hCluster J G hJ hG.
exists n; split=> // f hf.
have hfL := hTest f hf.
exists (total_scalar_pairing mu f (v n)),(A f); split.
  exact: (@total_lp_pairing_specification_and_bound R X mu hm q%:E p%:E f (v n) hpq hfL (hv n).1).1.
split; first exact: hW.2 f hfL.
have h := hCG f hf.
by move: h; rewrite hC /u; case: pselect.
Qed.
End WeakCluster.
