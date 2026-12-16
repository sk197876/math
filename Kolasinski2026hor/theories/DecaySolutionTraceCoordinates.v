(** MK2, proof of Lemma 9.12. The zero-trace comparison
    difference has scalar zero trace in each target coordinate,
    as required to apply Gilbarg and Trudinger (7.44). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanCoordinateMetric InnerMetric InnerNorm EuclideanHomInnerCharts
  DifferenceQuotientBasics SphereIntegralParametric
  EuclideanStiefelInnerSplitting HilbertFormCompactness RealNormUP NormDifferentialUP
  FiniteCoordinates Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  CurrentMapDifferential MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarLpLattice TotalScalarLpAlmostEquality FunctionLatticeSeminormUP
  PositiveFiniteLpStrictOrder LinfinitySequenceEnvelope ExtendedRealOrderLimit RealErrorOrderLimit.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevFirstOrderCoordinateTrace
  SobolevCompactTestDerivative SobolevCompactTestLp SobolevTraceGradientApproximation.
From MK2 Require Import VectorSobolevTrace DirichletSobolevCoordinateData WeakVectorTestCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionTraceCoordinates.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N n := (inner_norm (IP n)).
Local Notation hN n := (inner_norm_real_norm (IP n)).
Local Notation H := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation e := (@coordinate_basis R k).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior (N k) U x)
  (measurable_U : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation is_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) U).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation vval := (@distribution_test_value R (E k) (E l) (N k) (N l) (hN k) (hN l) U hU).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation S := (@distribution_test_space R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation sval := (@distribution_test_value R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation Smooth := (@distribution_smooth_space R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation ev := (@distribution_smooth_value R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation hS := (@distribution_smooth_laws R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation DS := (@distribution_smooth_derivatives R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation hDS := (@distribution_smooth_derivative_laws R (E k) R^o (N k) abs (hN k) hAbs U hU).
Local Notation c i := (@gt_one_coordinate_multiindex k i).
Local Notation deriv i :=
  (@distribution_test_iterated_derivative R (E k) R^o (N k) abs (hN k) hAbs U hU
    Smooth ev hS DS hDS (symmetric_monomial_tuple e (c i))).
Local Notation D theta := (@current_map_differential R k l U (vval theta)).
Local Notation Lim f := (extended_order_limit (fun n => (f n)%:E) 0%E).

Local Lemma scalar_norm_bound_on_base (f g : X -> R) :
  L f -> L g -> (forall x, 0 <= g x) ->
  (forall x, U x -> `|f x| <= g x) -> norm f <= norm g.
Proof.
move=> lp_f lp_g nonnegative bound.
have lp_abs := @total_scalar_lp_absolute R X mu is_mu (2:R)%:E f lp_f.
have equals : norm f = norm (fun x => `|f x|).
  apply/le_anti/andP; split.
  - by apply: (@finite_total_scalar_lp_norm_order R X mu is_mu (2:R)%:E _ _ lp_f lp_abs);
       move=> x; rewrite normr_id.
  - by apply: (@finite_total_scalar_lp_norm_order R X mu is_mu (2:R)%:E _ _ lp_abs lp_f);
       move=> x; rewrite normr_id.
rewrite equals.
apply: (@positive_finite_lp_norm_almost_order R X mu is_mu 2 _ _ lp_abs lp_g
  (fun x => normr_ge0 (f x)) nonnegative).
exact: (@measure_almost_everywhere_mono R X mu is_mu U _ bound
  (@measure_restrict_almost_everywhere_set R X Leb (@euclidean_lebesgue_is_measure R k) U)).
Qed.

Theorem mk2_9_12_comparison_scalar_zero_trace (mass : R) (u : E k -> E l) (F : E k -> H) :
  0 <= mass -> mu setT = mass%:E ->
  @mk2_6_16_vector_w1p_zero_trace R k l U hU 2 u F ->
  (forall j, @in_zero_trace_sobolev_space R k U hU 1%N 2 (fun x => u x j)) /\
  (forall j, L (fun x => u x j)) /\
  forall i j, L (fun x => F x (e i) j) /\
    has_weak_derivative hU (c i) (fun x => u x j) (fun x => F x (e i) j).
Proof.
move=> mass0 volume [sobolev approximate].
have hp : (1:R) < 2 := ltr1n R 2.
have [lp_u coordinates_F] := @mk2_7_6_vector_sobolev_coordinate_data R k l U hU measurable_U
  mass u F mass0 volume sobolev.
split; last by split.
move=> j.
pose radius n : R := (n.+1%:R)^-1.
have positive n : 0 < radius n by rewrite /radius invr_gt0 ltr0n.
have [theta estimates] := choice (fun n => approximate (radius n) (positive n)).
have [phi points] := choice (fun n => @mk2_6_11_weak_vector_test_coordinates R k l U hU (theta n)).
pose p n := phi n j.
pose w n i := sval (deriv i (p n)).
have lp_p n := @gt_7_24_smooth_test_lp R k U hU (p n) 2 (ltW hp).
have lp_w n i := @gt_7_24_smooth_test_lp R k U hU (deriv i (p n)) 2 (ltW hp).
have weak_w n i := @gt_7_22_compact_test_coordinate_weak_derivative_lone R k U hU (p n) i.
have lp_sub := @total_scalar_lp_subtract R X mu is_mu (2:R)%:E.
have norm0 f : L f -> 0 <= norm f.
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X mu is_mu (2:R)%:E)).
pose val_error n x := N l (vval (theta n) x-u x).
pose grad_error n x := NH (D (theta n) x-F x).
have radius_small eps : 0 < eps -> exists a, forall n, (a <= n)%N -> radius n < eps.
  move=> eps0.
  pose a := Num.bound eps^-1.
  have inv_bound : eps^-1 < a%:R by apply: archi_boundP; rewrite invr_ge0 (ltW eps0).
  exists a=> n an.
  have inv_next : eps^-1 < n.+1%:R.
    apply: lt_le_trans inv_bound _.
    by rewrite ler_nat; exact: leq_trans an (leqnSn n).
  rewrite /radius -div1r ltr_pdivrMr ?ltr0n //.
  by move: inv_next; rewrite -(ltr_pM2l eps0) mulfV ?gt_eqF.
have value_limit : Lim (fun n => norm (fun x => sval (p n) x-u x j)).
  apply: real_error_extended_order_limit=> eps eps0.
  have [a small] := radius_small eps eps0.
  exists a=> n an.
  have [_ [_ [lp_v [lp_g sum_bound]]]] := estimates n.
  have lp_error := lp_sub _ _ (lp_p n) (lp_u j).
  rewrite subr0 (ger0_norm (norm0 _ lp_error)).
  have size x : U x -> `|sval (p n) x-u x j| <= val_error n x.
    move=> Ux; rewrite /p ((points n).1 x j Ux).
    have bound := @euclidean_coordinate_norm_bound R l j (vval (theta n) x-u x).
    by rewrite !ffunE in bound.
  have compare : norm (fun x => sval (p n) x-u x j) <= norm (val_error n).
    have nonnegative x : 0 <= val_error n x := inner_norm_nonnegative (IP l) (vval (theta n) x-u x).
    exact (@scalar_norm_bound_on_base (fun x : X => sval (p n) x-u x j)
      (val_error n) lp_error lp_v nonnegative size).
  apply: le_lt_trans compare _.
  apply: lt_trans _ (small n an).
  have h0 := norm0 _ lp_g; change (is_true (norm (val_error n) + norm (grad_error n) < radius n)) in sum_bound.
  lra.
have gradient_limit i : Lim (fun n => norm (fun x => w n i x-F x (e i) j)).
  apply: real_error_extended_order_limit=> eps eps0.
  have [a small] := radius_small eps eps0.
  exists a=> n an.
  have [_ [_ [lp_v [lp_g sum_bound]]]] := estimates n.
  have lp_error := lp_sub _ _ (lp_w n i) (coordinates_F i j).1.
  rewrite subr0 (ger0_norm (norm0 _ lp_error)).
  have size x : U x -> `|w n i x-F x (e i) j| <= grad_error n x.
    move=> Ux; rewrite /w /p ((points n).2 i x j Ux).
    have entry := @euclidean_coordinate_norm_bound R l j ((D (theta n) x-F x) (e i)).
    rewrite -[(- F x)]scaleN1r hom_addE hom_scaleE scaleN1r !ffunE in entry.
    apply: le_trans entry _.
    by move: (@hilbert_hom_apply_bound R k l (D (theta n) x-F x) (e i));
      rewrite coordinate_basis_inner_norm mulr1.
  have compare : norm (fun x => w n i x-F x (e i) j) <= norm (grad_error n).
    have nonnegative x : 0 <= grad_error n x :=
      inner_norm_nonnegative (@euclidean_hom_inner_productP R k l) (D (theta n) x-F x).
    exact (@scalar_norm_bound_on_base (fun x : X => w n i x-F x (e i) j)
      (grad_error n) lp_error lp_g nonnegative size).
  apply: le_lt_trans compare _.
  apply: lt_trans _ (small n an).
  have h0 := norm0 _ lp_v; change (is_true (norm (val_error n) + norm (grad_error n) < radius n)) in sum_bound.
  lra.
exact: (@gt_7_22_zero_trace_from_coordinate_approximations R k U hU measurable_U 2 mass
  (fun x => u x j) (fun i x => F x (e i) j) p w hp mass0 volume (lp_u j)
  (fun i => conj (coordinates_F i j).2 (coordinates_F i j).1)
  (fun n i => conj (weak_w n i) (lp_w n i)) value_limit gradient_limit).
Qed.

End DecaySolutionTraceCoordinates.
