(** Federer (1969), 5.2.2, p. 533. A scalar family
    with a common local modulus and a distributional
    limit has bounded values at every point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP RealMetricBackground
  Distributions MeasureIntegralUP RealSubsetIntegralGraph SummableRealFunctionUP
  EllipticEquicontinuity EllipticDistributionLimitUP EllipticPositiveTest EllipticTestAverageBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarValueBound.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hI := (@euclidean_inner_productP R m).
Local Notation IT := (inner_metric_space hI).
Local Notation NX := (inner_norm hI).
Local Notation GX := (inner_norm_real_norm hI).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable g : nat -> IT -> S.
Variable T : DD.

(** Source for [elliptic_scalar_family_pointwise_bounded]: Federer
    5.2.2, p. 533. Pair the family with a nonnegative test of
    mass one in a small ball. The oscillation controls the error
    between the pairing and the value at the centre. *)
Theorem elliptic_scalar_family_pointwise_bounded :
  @elliptic_uniform_modulus R IT S U g ->
  @is_elliptic_scalar_distribution_limit R m U hU T g ->
  forall b : IT, U b -> exists M : R, 0 <= M /\ forall i, `|g i b| <= M.
Proof.
move=> hMod hLimit b hb.
have [d [hd hD]] := hMod b hb (1:R) ltr01.
have [s [hs hS]] := @hU b hb.
pose r := Num.min d s/2.
have hmin : 0 < Num.min d s by rewrite lt_min hd hs.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have hlt : r < Num.min d s by rewrite /r; lra.
have hrd : r < d.
  apply: lt_le_trans hlt _; by rewrite ge_min lexx.
have hrs : r < s.
  apply: lt_le_trans hlt _; by rewrite ge_min lexx orbT.
have hBU : [set x : X | NX (x-b) <= r] `<=` U.
  move=> x hx.
  have h := hS (x-b) (le_lt_trans hx hrs).
  by rewrite addrC subrK in h.
have [psi [hPos [hOff hMass]]] := @elliptic_positive_unit_test R m U hU b r hr hBU.
have [a [hInt hCvg]] := hLimit psi.
have [C [hC hCB]] := elliptic_convergent_test_values_bounded hCvg.
exists (C+1); split; first exact: addr_ge0 hC ler01.
move=> i.
pose p x := (g i x : R)*tv psi x.
have hPzero x : ~ U x -> p x = 0.
  move=> hx.
  have hxR : r <= NX (x-b).
    rewrite leNgt; apply/negP=> hlt'; exact: hx (hBU x (ltW hlt')).
  by rewrite /p (hOff x hxR) mulr0.
have hIn := (@real_subset_integral_total R IT mu U p p (a i)%:E
  (fun _ _ => erefl _) hPzero).1 (hInt i).
have hOsc x : tv psi x != 0 -> `|g i x-g i b| <= 1.
  move=> hx.
  have hxR : NX (x-b) < r.
    rewrite ltNge; apply/negP=> hge.
    by move: hx; rewrite (hOff x hge) eqxx.
  have hxU := hBU x (ltW hxR).
  have hbx : mdist b x < d.
    rewrite metric_sym inner_metric_distanceE.
    exact: lt_trans hxR hrd.
  have h := hD i x hxU hbx.
  rewrite metric_sym real_line_metric_distanceE in h.
  exact: ltW h.
have hAverage := @elliptic_positive_test_average_bound R IT mu
  (euclidean_lebesgue_is_measure R m) (tv psi) (g i) b 1 (a i)
  hPos ler01 hOsc hMass hIn.
have hTriangle := ler_normD (g i b-a i) (a i).
have hSwap := normrN (a i-g i b).
rewrite opprB in hSwap.
rewrite subrK hSwap in hTriangle.
apply: le_trans hTriangle _.
rewrite addrC.
exact: (lerD (hCB i) hAverage).
Qed.
End ScalarValueBound.
