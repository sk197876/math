(** Isakov (1987), Section 3, pp. 284–285. With a linear remainder
    modulus, the two-centre coefficient comparison gives a Whitney
    modulus bounded by a constant times the distance. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume HilbertFormCompactness SymmetricMultiIndices ProductSections
  MetricClosedBalls CoveringFamilyUP SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm
  PolynomialTaylor PolynomialFunctions ExtendedSupremumUP WhitneyModulusUP.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformTaylorComparison UniformLinearRemainder
  PolynomialSampling TwoCentreNormalisation PolynomialJet NormalisedJetCoefficients DividedCoefficientBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearWhitneyCondition.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation seminorm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).1.
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B a t := (@metric_open_ball R X a t).
Local Notation K a t := (@metric_closed_ball R X a t).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (C : set X) (f : M -> E -> Y).
Local Notation P := (@isakov_1_jet_polynomial R n m r f).
Local Notation T := (@isakov_1_taylor_polynomial R n m r f zero).
Local Notation S b := (@isakov_2_linear_exceptional_increments R n m r C f b).
Local Notation translated b a t := (@isakov_translated_increment_exception R n (S b) a t).
Local Notation difference := (@whitney_difference_norm R n Y (N m) P).
Local Notation modulus := (@whitney_modulus R n Y (N m) r P).
Local Notation jet := (@is_whitney_jet_family R n Y (N m) r P).

Lemma isakov_2_linear_taylor_error_off_exception (b : R) (a z : X) (t : R) :
  C a -> a <> z -> B a t z -> ~ translated b a t z -> N m (f zero z-T a z) <= b*(N n (z-a))^+r.+1.
Proof.
move=> Ca different near not_exception.
have not_bad : ~ S b (a,z-a) by move=> bad; apply: not_exception; split=> //; exact: ltW near.
have Cz : C z.
  apply: contrapT=> outside; apply: not_bad; right.
  by rewrite /isakov_1_outside_compact_increments /preimage /mkset /= addrC subrK.
rewrite leNgt; apply/negP=> error; apply: not_bad; left.
rewrite /isakov_taylor_bad_increments /isakov_taylor_bad_increments_for_gauge /mkset /= (addrC a (z-a)) subrK.
split=> //; split=> //; split=> //.
by move/eqP; rewrite subr_eq0=> /eqP equal; exact: different (esym equal).
Qed.

Theorem isakov_2_uniform_linear_whitney_condition :
  exists eta : R, 0 < eta /\ forall (F : set X) (b radius : R),
    F `<=` C -> 0 < b -> 0 < radius ->
    (forall x t, F x -> 0 < t -> t < radius ->
      (L (product_vertical_section (S b) x `&` K (0%R:X) t) <= (eta*omega*t^+n)%:E)%E) ->
    forall A, compact A -> A `<=` F -> jet A /\
    exists B' : R, 0 < B' /\ forall D, D `<=` A -> forall t, 0 < t < radius -> (modulus D t <= (B'*t)%:E)%E.
Proof.
have [q [A0 [q0 [A0_positive compare]]]] := @isakov_uniform_lens_comparison_coefficients R n m r f r.+1.
pose two_power := (2:R)^+n.
have power0 : 0 < two_power by rewrite exprn_gt0 ?ltr0n.
pose eta := q/(4*two_power).
have eta0 : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?ltr0n.
have small_eta : 2*eta*two_power < q.
  have nonzero : two_power != 0 := lt0r_neq0 power0.
  have equal : 2*eta*two_power = q/2.
    rewrite /eta invfM.
    have -> : 2*(q*((4:R)^-1*two_power^-1))*two_power = q*(2*(4:R)^-1)*(two_power^-1*two_power) by ring.
    by rewrite mulVf // mulr1; field.
  by rewrite equal ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
exists eta; split=> // F b radius F_C b0 radius0 uniform A compact_A A_F.
have [K0 bounds] := choice (fun i => @isakov_1_divided_coefficient_operator_bound R n m i).
pose coefficient i := K0 i*(m%:R*(A0*(2*b)))*((r-i)%N`!)%:R.
have coefficient0 i : 0 <= coefficient i by rewrite /coefficient !mulr_ge0 ?ler0n ?(bounds i).1 ?ltW.
pose total := 1+\sum_(i : 'I_r.+1) coefficient i.
have total0 : 0 < total.
  rewrite /total; apply: lt_le_trans ltr01 _.
  by rewrite lerDl; apply: sumr_ge0=> i _; exact: coefficient0.
have part i : (i <= r)%N -> coefficient i <= total.
  move=> ir; pose j : 'I_r.+1 := @Ordinal r.+1 i (ltac:(by rewrite ltnS)).
  rewrite /total (bigD1 j) //=.
  have remaining : 0 <= \sum_(h : 'I_r.+1 | h != j) coefficient h.
    by apply: sumr_ge0=> h _; exact: coefficient0.
  lra.
have linear_bound D : D `<=` A -> forall t, 0 < t < radius -> (modulus D t <= (total*t)%:E)%E.
  move=> D_A t /andP[t0 t_radius].
  apply: (extended_supremum_least (@whitney_modulusP R n Y (N m) r P D t))=> u.
  move=> [[i [y [x [q' [ir [Dy [Dx [d0 [dt [norm_eq ->]]]]]]]]]]|->]; last by rewrite lee_fin mulr_ge0 ?ltW.
  pose d := N n (y-x).
  have d_radius : d < radius := le_lt_trans dt t_radius.
  have Fx := A_F x (D_A x Dx).
  have Fy := A_F y (D_A y Dy).
  pose c := @isakov_1_rescaled_polynomial_coefficients R n m r (P x) (P y) x y.
  have evaluation i' z : @isakov_lemma_1_polynomial_value R n r (c i') (@isakov_1_normalise R n x y z) =
      (T x z-T y z) i'.
    by rewrite -!isakov_1_jet_polynomial_value; apply: isakov_1_rescaled_polynomial_evaluation=> //;
      exact: isakov_1_jet_polynomial_degree.
  have xy_dist : mdist y x = d by rewrite inner_metric_distanceE.
  have yx_dist : mdist x y = d by rewrite metric_sym xy_dist.
  have good_x z : B x d z -> B y d z -> ~ translated b x d z -> N m (f zero z-T x z) <= b*(N n (z-x))^+r.+1.
    move=> near_x near_y outside.
    have x_ne_z : x <> z by move=> equal; subst z; move: near_y; rewrite /metric_open_ball /mkset xy_dist ltxx.
    exact: (@isakov_2_linear_taylor_error_off_exception b x z d (F_C x Fx) x_ne_z near_x outside).
  have good_y z : B x d z -> B y d z -> ~ translated b y d z -> N m (f zero z-T y z) <= b*(N n (z-y))^+r.+1.
    move=> near_x near_y outside.
    have y_ne_z : y <> z by move=> equal; subst z; move: near_x; rewrite /metric_open_ball /mkset yx_dist ltxx.
    exact: (@isakov_2_linear_taylor_error_off_exception b y z d (F_C y Fy) y_ne_z near_y outside).
  have coef := compare x y eta b (S b) c d0 (ltW eta0) (ltW b0) small_eta
    (uniform x d Fx d0 d_radius) (uniform y d Fy d0 d_radius) good_x good_y evaluation.
  pose bound := A0*(2*b*d^+r.+1).
  pose J := polynomial_taylor_coefficient (P x) i x-polynomial_taylor_coefficient (P y) i x.
  have op := (bounds i).2 J (m%:R*(bound/d^+i))
    (@isakov_1_divided_coefficient_after_rescaling R n m r (P x) (P y) x y i bound d0 ir coef).
  have reverse : (difference i y x <= (K0 i*(m%:R*(bound/d^+i)))%:E)%E.
    apply/symmetric_operator_norm_bound=> v unit_v.
    have estimate := (@symmetric_operator_norm_bound R E Y (N n) (seminorm n) (N m) i J _).1 op v unit_v.
    rewrite -opprB -scaleN1r sform_scaleE scaleN1r inner_normN.
    exact: estimate.
  rewrite norm_eq lee_fin in reverse.
  have power : d^+r.+1 = d*d^+(r-i)%N*d^+i by rewrite exprS -mulrA -exprD subnK.
  have di0 : 0 < d^+i := exprn_gt0 i d0.
  have rearrange : bound/d^+i = A0*(2*b)*d*d^+(r-i)%N.
    rewrite /bound power.
    have -> : A0*(2*b*(d*d^+(r-i)%N*d^+i)) = (A0*(2*b)*d*d^+(r-i)%N)*d^+i by ring.
    by rewrite mulfK ?gt_eqF.
  rewrite rearrange in reverse.
  rewrite lee_fin.
  have inv0 : 0 <= d^-(r-i)%N by rewrite invr_ge0 exprn_ge0 ?ltW.
  have factorial0 : 0 <= ((r-i)%N`!)%:R :> R := ler0n R _.
  apply: le_trans (ler_wpM2r factorial0 (ler_wpM2r inv0 reverse)) _.
  have cancel : d^+(r-i)%N*d^-(r-i)%N = 1 by rewrite mulfV ?gt_eqF ?exprn_gt0.
  have regroup : K0 i*(m%:R*(A0*(2*b)*d*d^+(r-i)%N))*d^-(r-i)%N*((r-i)%N`!)%:R =
      (coefficient i*d)*(d^+(r-i)%N*d^-(r-i)%N) by rewrite /coefficient; ring.
  rewrite regroup cancel mulr1.
  exact: le_trans (@ler_wpM2r R d (ltW d0) _ _ (part i ir)) (@ler_wpM2l R total (ltW total0) _ _ dt).
split; last by exists total.
split; first exact: compact_closed (@metric_hausdorff R X) compact_A.
split; first by move=> x _; exact: isakov_1_jet_polynomial_degree.
move=> D D_A _ tolerance tolerance0.
pose delta := Num.min radius (tolerance/total)/2.
have min0 : 0 < Num.min radius (tolerance/total) by rewrite lt_min radius0 divr_gt0.
have delta0 : 0 < delta by rewrite /delta divr_gt0 ?ltr0n.
have delta_min : delta < Num.min radius (tolerance/total).
  by rewrite /delta ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have /andP[delta_radius delta_tolerance] : (delta < radius) && (delta < tolerance/total).
  by move: delta_min; rewrite lt_min.
exists delta; split=> // t t0 t_delta.
apply: le_trans (linear_bound D D_A t (andb_true_intro (conj t0 (le_lt_trans t_delta delta_radius)))) _.
rewrite lee_fin mulrC -ler_pdivlMr //.
exact: le_trans t_delta (ltW delta_tolerance).
Qed.

End LinearWhitneyCondition.
