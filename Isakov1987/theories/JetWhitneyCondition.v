(** Isakov (1987), proof of Theorem 1, pp. 282–283. Use the
    estimates of the normalised polynomial coefficients to verify
    the uniform little-o Whitney inequalities on the good set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume HilbertFormCompactness SymmetricMultiIndices ProductSections MetricClosedBalls
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm PolynomialTaylor PolynomialFunctions
  ExtendedSupremumUP WhitneyModulusUP.
From Isakov1987 Require Import ApproximateJet UniformTaylorGoodSet UniformTaylorComparison
  PolynomialSampling TwoCentreNormalisation PolynomialJet NormalisedJetCoefficients DividedCoefficientBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WhitneyCondition.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation seminorm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).1.
Local Notation ON := (symmetric_operator_norm (seminorm n) (N m)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B t := (@metric_closed_ball R X (0%R:X) t).
Local Notation M := (symmetric_multi_index n).
Local Notation radius cutoff j := (((cutoff j).+1%:R:R)^-1).
Local Notation epsilon j := ((j.+1%:R:R)^-1).
Variables (C : set X) (f : M -> E -> Y).
Local Notation P := (@isakov_1_jet_polynomial R n m r f).
Local Notation exceptions j := (@isakov_1_exceptional_taylor_increments R n m r C f j).
Local Notation jet := (@is_whitney_jet_family R n Y (N m) r P).
Local Notation difference := (@whitney_difference_norm R n Y (N m) P).

Theorem isakov_1_uniform_sets_whitney_condition :
  exists eta : R, 0 < eta /\ forall (F : set X) (cutoff : nat -> nat),
    F `<=` C ->
    (forall j x t, F x -> 0 < t -> t < radius cutoff j ->
      (L (product_vertical_section (exceptions j) x `&` B t) <= (eta*omega*t^+n)%:E)%E) ->
    forall K, compact K -> K `<=` F -> jet K.
Proof.
have [q [A [q0 [A0 compare]]]] := @isakov_1_uniform_comparison_coefficients R n m r C f.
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
have [D bounds] := choice (fun i => @isakov_1_divided_coefficient_operator_bound R n m i).
pose coefficient i := (D i * (m%:R * (A*2)) * ((r-i)%N`!)%:R).
have coefficient0 i : 0 <= coefficient i.
  by rewrite /coefficient !mulr_ge0 ?ler0n ?(bounds i).1 ?ltW.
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
exists eta; split=> // F cutoff F_C uniform K compact_K K_F.
split; first by exact: compact_closed (@metric_hausdorff R X) compact_K.
split; first by move=> x _; exact: isakov_1_jet_polynomial_degree.
move=> S S_K _ tolerance tolerance0.
have ratio0 : 0 <= total/tolerance := divr_ge0 (ltW total0) (ltW tolerance0).
pose j := Num.bound (total/tolerance).
have large_j : total/tolerance < j.+1%:R.
  by apply: lt_le_trans (archi_boundP ratio0) _; rewrite ler_nat leqnSn.
have eps0 : 0 < epsilon j by rewrite invr_gt0 ltr0n.
have rate : total*epsilon j <= tolerance.
  apply: ltW; rewrite ltr_pdivrMr ?ltr0n //.
  by move: large_j; rewrite ltr_pdivrMr // mulrC.
pose delta := radius cutoff j/2.
have rad0 : 0 < radius cutoff j by rewrite invr_gt0 ltr0n.
have delta0 : 0 < delta by rewrite /delta divr_gt0 ?ltr0n.
have delta_lt : delta < radius cutoff j.
  by rewrite /delta ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
exists delta; split=> // t t0 t_delta.
apply: (extended_supremum_least (@whitney_modulusP R n Y (N m) r P S t))=> u.
move=> [[i [y [x [q' [ir [Sy [Sx [d0 [dt [norm_eq ->]]]]]]]]]]|->]; last by rewrite lee_fin ltW.
pose d := N n (y-x).
have d_rad : d < radius cutoff j := le_lt_trans (le_trans dt t_delta) delta_lt.
have Fx := K_F x (S_K x Sx).
have Fy := K_F y (S_K y Sy).
pose c := @isakov_1_rescaled_polynomial_coefficients R n m r (P x) (P y) x y.
have same p z : @isakov_lemma_1_polynomial_value R n r (c p) (@isakov_1_normalise R n x y z) =
    (@isakov_1_taylor_polynomial R n m r f (symmetric_multi_zero n) x z-
     @isakov_1_taylor_polynomial R n m r f (symmetric_multi_zero n) y z) p.
  by rewrite -!isakov_1_jet_polynomial_value; apply: isakov_1_rescaled_polynomial_evaluation=> //;
    exact: isakov_1_jet_polynomial_degree.
have coef_estimate := compare x y j eta c (F_C x Fx) (F_C y Fy) d0 (ltW eta0) small_eta
  (uniform j x d Fx d0 d_rad) (uniform j y d Fy d0 d_rad) same.
pose b := A*(2*epsilon j*d^+r).
pose J := polynomial_taylor_coefficient (P x) i x-polynomial_taylor_coefficient (P y) i x.
have op := (bounds i).2 J (m%:R*(b/d^+i))
  (@isakov_1_divided_coefficient_after_rescaling R n m r (P x) (P y) x y i b d0 ir coef_estimate).
have reverse : (difference i y x <= (D i*(m%:R*(b/d^+i)))%:E)%E.
  apply/symmetric_operator_norm_bound=> v unit_v.
  have estimate := (@symmetric_operator_norm_bound R E Y (N n) (seminorm n) (N m) i J _).1 op v unit_v.
  rewrite -opprB -scaleN1r sform_scaleE scaleN1r inner_normN.
  exact: estimate.
rewrite norm_eq lee_fin in reverse.
have power : d^+r = d^+(r-i)%N*d^+i by rewrite -exprD subnK.
have di0 : 0 < d^+i := exprn_gt0 i d0.
have result : q' <= (D i*(m%:R*(A*2)))*epsilon j*d^+(r-i)%N.
  apply: le_trans reverse _.
  have rearrange : b/d^+i = ((A*2)*epsilon j*d^+(r-i)%N).
    rewrite /b power.
    have -> : A*(2*epsilon j*(d^+(r-i)%N*d^+i)) = ((A*2)*epsilon j*d^+(r-i)%N)*d^+i by ring.
    by rewrite mulfK ?gt_eqF.
  rewrite rearrange.
  have -> : D i*(m%:R*((A*2)*epsilon j*d^+(r-i)%N)) =
      (D i*(m%:R*(A*2)))*epsilon j*d^+(r-i)%N by ring.
  exact: lexx.
rewrite lee_fin.
have inv0 : 0 <= d^-(r-i)%N by rewrite invr_ge0 exprn_ge0 ?ltW.
have factorial0 : 0 <= ((r-i)%N`!)%:R :> R := ler0n R _.
apply: le_trans (ler_wpM2r factorial0 (ler_wpM2r inv0 result)) _.
have cancel : d^+(r-i)%N*d^-(r-i)%N = 1 by rewrite mulfV ?gt_eqF ?exprn_gt0.
have product : (D i*(m%:R*(A*2)))*epsilon j*d^+(r-i)%N*d^-(r-i)%N*((r-i)%N`!)%:R =
    coefficient i * epsilon j.
  have reorder : (D i*(m%:R*(A*2)))*epsilon j*d^+(r-i)%N*d^-(r-i)%N*((r-i)%N`!)%:R =
      (coefficient i*epsilon j)*(d^+(r-i)%N*d^-(r-i)%N) by rewrite /coefficient; ring.
  by rewrite reorder cancel mulr1.
rewrite product.
exact: le_trans (ler_wpM2r (ltW eps0) (part i ir)) rate.
Qed.

End WhitneyCondition.
