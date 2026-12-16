(** Isakov (1987), Theorem 2, pp. 284–285. In the proof of
    Theorem 1 replace the integer Taylor error by the error
    with the power modulus. The same normalised lens controls
    each Taylor coefficient of the difference. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanLebesgueDimensions EuclideanBallVolume
  MetricClosedBalls CoveringFamilyUP ProductSections
  SymmetricMultiIndices SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm PolynomialTaylor
  PolynomialFunctions PolynomialRepresentations
  WhitneyModulusUP RealPower.
From Isakov1987 Require Import ApproximateJet PolynomialJet UniformTaylorComparison TwoCentreNormalisation
  PolynomialSampling NormalisedJetCoefficients DividedCoefficientBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderTaylorComparison.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (C : set X) (f : M -> E -> Y) (alpha : R).
Local Notation P := (@isakov_1_jet_polynomial R n m r f).
Local Notation T := (@isakov_1_taylor_polynomial R n m r f zero).
Local Notation dist x y := (N n (y-x)).
Local Notation height d := (d^+r*real_power d alpha).
Local Notation difference := (@whitney_difference_norm R n Y (N m) P).

Theorem isakov_2_holder_lens_taylor_comparison :
  0 < alpha -> exists eta : R, 0 < eta /\ exists D : nat -> R, (forall i, 0 <= D i) /\
  forall (x y : X) (b : R) (S : set (X * X)),
    let d := dist x y in
    0 < d -> 0 <= b ->
    (L (product_vertical_section S x `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
    (L (product_vertical_section S y `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
    (forall z, B x d z -> B y d z -> ~isakov_translated_increment_exception S x d z ->
      N m (f zero z-T x z) <= b*height (dist x z)) ->
    (forall z, B x d z -> B y d z -> ~isakov_translated_increment_exception S y d z ->
      N m (f zero z-T y z) <= b*height (dist y z)) ->
    forall i, (i <= r)%N -> (difference i y x <= (D i*b*d^+(r-i)%N*real_power d alpha)%:E)%E.
Proof.
move=> alpha0.
have [q [A [q0 [A0 lens]]]] := @isakov_uniform_lens_comparison_coefficients R n m r f 0.
pose two := (2:R)^+n.
have two0 : 0 < two by rewrite /two exprn_gt0 ?ltr0n.
pose eta := q/(4*two).
have eta0 : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?ltr0n.
have density_cap : 2*eta*two < q.
  have half : 2*eta*two=q/2.
    rewrite /eta invfM.
    have -> : 2*(q*((4:R)^-1*two^-1))*two = q*(2*(4:R)^-1)*(two^-1*two) by ring.
    by rewrite mulVf ?gt_eqF // mulr1; field.
  by rewrite half ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have [op operator_bound] := choice (fun i => @isakov_1_divided_coefficient_operator_bound R n m i).
pose D i := op i*(m%:R*(A*2)).
have D0 i : 0 <= D i by rewrite /D !mulr_ge0 ?ler0n ?(operator_bound i).1 ?ltW.
exists eta; split; first exact eta0.
exists D; split; first exact D0.
move=> x y b S d d0 b0 mass_x mass_y error_x error_y i ir.
pose c := @isakov_1_rescaled_polynomial_coefficients R n m r (P x) (P y) x y.
pose B0 := b*height d.
have B00 : 0 <= B0 := mulr_ge0 b0 (mulr_ge0 (exprn_ge0 _ (ltW d0)) (real_power_nonnegative _ _)).
have bigger a z : B a d z -> b*height (dist a z) <= B0.
  move=> az.
  have ad := inner_norm_nonnegative (@euclidean_inner_productP R n) (z-a).
  have near : dist a z <= d.
    by move: az; rewrite /metric_open_ball /mkset (metric_sym a z) inner_metric_distanceE; exact: ltW.
  have gauge := ler_pM (exprn_ge0 r ad) (real_power_nonnegative (dist a z) alpha)
    (@lerXn2r R r _ _ ad (ltW d0) near) (@real_power_monotone R _ _ alpha ad near alpha0).
  exact (@ler_wpM2l R b b0 _ _ gauge).
have evaluation p z : @isakov_lemma_1_polynomial_value R n r (c p) (@isakov_1_normalise R n x y z) =
    (T x z-T y z) p.
  by rewrite -!isakov_1_jet_polynomial_value; apply: isakov_1_rescaled_polynomial_evaluation=> //;
    exact: isakov_1_jet_polynomial_degree.
have coefficients := lens x y eta B0 S c d0 (ltW eta0) B00 density_cap mass_x mass_y
  (fun z zx zy outside => ltac:(rewrite expr0 mulr1; exact: le_trans (error_x z zx zy outside) (bigger x z zx)))
  (fun z zx zy outside => ltac:(rewrite expr0 mulr1; exact: le_trans (error_y z zx zy outside) (bigger y z zy))) evaluation.
rewrite expr0 mulr1 in coefficients.
pose bound := A*(2*B0).
pose J := polynomial_taylor_coefficient (P x) i x-polynomial_taylor_coefficient (P y) i x.
have op_bound := (operator_bound i).2 J (m%:R*(bound/d^+i))
  (@isakov_1_divided_coefficient_after_rescaling R n m r (P x) (P y) x y i bound d0 ir coefficients).
have cap : (difference i y x <= (op i*(m%:R*(bound/d^+i)))%:E)%E.
  apply/symmetric_operator_norm_bound=> v unit_v.
  have estimate := (@symmetric_operator_norm_bound R E Y (N n) (hN n).1 (N m) i J _).1 op_bound v unit_v.
  rewrite -opprB -scaleN1r sform_scaleE scaleN1r inner_normN.
  exact estimate.
have powers : d^+r = d^+(r-i)%N*d^+i by rewrite -exprD subnK.
have cancel : bound/d^+i=(A*2)*b*d^+(r-i)%N*real_power d alpha.
  rewrite /bound /B0 powers.
  have identity : A*(2*(b*(d^+(r-i)%N*d^+i*real_power d alpha))) =
      ((A*2)*b*d^+(r-i)%N*real_power d alpha)*d^+i by ring.
  by rewrite identity mulfK ?gt_eqF ?exprn_gt0.
have regroup : op i*(m%:R*(bound/d^+i))=D i*b*d^+(r-i)%N*real_power d alpha.
  by rewrite cancel /D; ring.
by rewrite regroup in cap.
Qed.

End HolderTaylorComparison.
