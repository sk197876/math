(** Santilli (2019), Remark 2.4, p. 1019, for approximate
    differentiability of integer order. Isakov's finite
    polynomial sampling estimate supplies the coefficient
    bound in the uniqueness argument. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  FiniteCoordinates EuclideanLebesgueDimensions EuclideanBallVolume EuclideanCoordinateMetric HilbertFormCompactness RealNormUP
  MeasureUP MeasureBasic MeasureRestriction MetricClosedBalls CoveringFamilyUP MetricDensities
  MetricDensityZero MetricDensityZeroUnions Hom HomogeneousHom LinearBasis
  SymmetricForms SymmetricFormExtension SymmetricFormIsomorphism SymmetricDividedBasis
  SymmetricDividedMonomials SymmetricMultiIndices SymmetricIndexBounds
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorExactExpansion.
From Isakov1987 Require Import PolynomialSampling TwoCentreCoefficientBound TwoCentreNormalisation NormalisedJetCoefficients.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximatePolynomialUniqueness.
Variables (R : realType) (m l k : nat).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation B a t := (@metric_open_ball R X a t).
Local Notation K a t := (@metric_closed_ball R X a t).
Variables (A : set X) (f : E -> Y) (a : X) (P Q : PolynomialFunction E Y).
Local Notation bad P s := ((A `\` [set a]) `&` [set z : X | s < N l (f z-P z)/(N m (z-a))^+k]).
Local Notation D i := (polynomial_taylor_coefficient P i a-polynomial_taylor_coefficient Q i a).

Theorem santilli_2_4_polynomial_unique_integer_order :
  (0 < m)%N -> @santilli_2_3_density_zero R m (~` A) a ->
  @santilli_2_3_polynomial_candidate R m l A f a k 0 P ->
  @santilli_2_3_polynomial_candidate R m l A f a k 0 Q -> P = Q.
Proof.
move=> m0 outside_zero [degree_P [_ [approx_P _]]] [degree_Q [_ [approx_Q _]]].
have [q [M [q0 [M0 sample]]]] := @isakov_1_two_centre_coefficient_bound R m k.
pose power := (2:R)^+m.
have power0 : 0 < power by rewrite exprn_gt0 ?ltr0n.
pose eta := q/(4*power).
have eta0 : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?ltr0n.
have small_eta : 2*eta*power < q.
  have equal : 2*eta*power = q/2 by rewrite /eta; field; exact: lt0r_neq0 power0.
  by rewrite equal ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
pose u := @coordinate_basis R m (Ordinal m0).
have norm_u : N m u = 1 by rewrite /u euclidean_coordinate_unit_norm.
have divided_zero i : (i <= k)%N -> forall b : symmetric_indices m i,
    sform_homogeneous (D i) (symmetric_divided_monomial (@coordinate_basis R m) (symmetric_indices_unbound b)) = 0.
  move=> ik b.
  pose v := sform_homogeneous (D i) (symmetric_divided_monomial (@coordinate_basis R m) (symmetric_indices_unbound b)).
  have estimate s : 0 < s -> N l v <= l%:R*(M*2)*s.
    move=> s0; pose bad_set := ((~` A) `|` bad P s) `|` bad Q s.
    have null_bad : @santilli_2_3_density_zero R m bad_set a.
      apply: (@metric_restricted_density_zero_union R X m L _ _ a LM _ (approx_Q erefl s s0)).
      exact: (@metric_restricted_density_zero_union R X m L _ _ a LM outside_zero (approx_P erefl s s0)).
    have m_bad := @measure_restrict_is_measure R X L LM bad_set.
    have [delta [delta0 estimate_mass]] := (@metric_upper_density_zero_iff_small R X m _ a m_bad).1 null_bad.1 eta eta0.
    pose d := Num.min delta 1/2.
    have min0 : 0 < Num.min delta 1 by rewrite lt_min delta0 ltr01.
    have d0 : 0 < d by rewrite /d divr_gt0 ?ltr0n.
    have small : d < Num.min delta 1 by rewrite /d ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
    have min_delta : Num.min delta 1 <= delta by rewrite ge_min lexx.
    have min_one : Num.min delta 1 <= 1 by rewrite ge_min lexx orbT.
    have d_delta : d < delta := lt_le_trans small min_delta.
    have d_one : d <= 1 := le_trans (ltW small) min_one.
    pose y : X := a+d*:u.
    have distance : N m (y-a) = d.
      by rewrite /y (addrC a (d*:u)) addrK inner_normZ norm_u mulr1 (ger0_norm (ltW d0)).
    pose S := bad_set `&` K a d.
    have volume : L (B a d) = (omega*d^+m)%:E.
      have -> : B a d = [set z : X | `|z-a| < d].
        by apply/seteqP; split=> z; rewrite /metric_open_ball /mkset /= metric_sym inner_metric_distanceE inner_norm_topologyE.
      by rewrite euclidean_ball_measure.
    have mass_S : (L S <= eta%:E * L (B a (N m (y-a))))%E.
      rewrite distance volume.
      have mass_bound := estimate_mass d (andb_true_intro (conj d0 d_delta)).
      have denominator := @metric_ball_density_denominator_positive R m d d0.
      by move: mass_bound; rewrite /metric_ball_density /measure_restrict -/S inver (gt_eqF denominator) lee_pdivrMr.
    have mass_empty : (L set0 <= eta%:E * L (B y (N m (y-a))))%E.
      rewrite (measure_empty LM); apply: mule_ge0; first by rewrite lee_fin (ltW eta0).
      exact: measure_nonnegative LM _.
    pose c := @isakov_1_rescaled_polynomial_coefficients R m l k P Q a y.
    have small_error z : ((B a (N m (y-a)) `&` B y (N m (y-a))) `\` (S `|` set0)) z ->
        N l (P z-Q z) <= 2*s*d^+k.
      move=> [[near_a near_y] outside].
      rewrite distance in near_a near_y.
      have good : ~ bad_set z by move=> bad_z; apply: outside; left; split=> //; exact: ltW near_a.
      have Az : A z by apply: contrapT=> nA; apply: good; left; left.
      have not_same : z <> a.
        move=> equal; subst z; move: near_y; rewrite /metric_open_ball /mkset /= inner_metric_distanceE distance ltxx.
        by [].
      have nz0 : 0 < N m (z-a) by rewrite inner_norm_gt0 subr_eq0; exact/eqP.
      have num0 : 0 < (N m (z-a))^+k := exprn_gt0 k nz0.
      have size : N m (z-a) <= d by move: near_a; rewrite /metric_open_ball /mkset /= metric_sym inner_metric_distanceE; exact: ltW.
      have size_k : (N m (z-a))^+k <= d^+k := lerXn2r k (ltW nz0) (ltW d0) size.
      have error_P : N l (f z-P z) <= s*(N m (z-a))^+k.
        rewrite leNgt; apply/negP=> error; apply: good; left; right; split; first by split.
        by rewrite /mkset ltr_pdivlMr.
      have error_Q : N l (f z-Q z) <= s*(N m (z-a))^+k.
        rewrite leNgt; apply/negP=> error; apply: good; right; split; first by split.
        by rewrite /mkset ltr_pdivlMr.
      have difference : P z-Q z = -(f z-P z)+(f z-Q z).
        by rewrite opprB [f z-Q z]addrC addrACA addNr addr0.
      rewrite difference; apply: le_trans (real_seminorm_triangle (inner_norm_real_norm (@euclidean_inner_productP R l)).1 _ _) _.
      rewrite inner_normN; apply: le_trans (lerD error_P error_Q) _.
      have sum : s*(N m (z-a))^+k+s*(N m (z-a))^+k = (2*s)*(N m (z-a))^+k by ring.
      by rewrite sum; apply: ler_wpM2l size_k; exact: mulr_ge0 (ler0n R 2) (ltW s0).
    have coeff p j : `|c p j| <= M*(2*s*d^+k).
      have bound0 : 0 <= 2*s*d^+k := mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW s0)) (exprn_ge0 _ (ltW d0)).
      apply: (sample a y S set0 (c p) eta (2*s*d^+k) (ltac:(by rewrite distance)) (ltW eta0)
        bound0 small_eta mass_S mass_empty)=> z near.
      rewrite (@isakov_1_rescaled_polynomial_evaluation R m l k P Q a y (ltac:(by rewrite distance)) degree_P degree_Q).
      exact: le_trans (@euclidean_coordinate_norm_bound R l p (P z-Q z)) (small_error z near).
    have scaled := @isakov_1_divided_coefficient_after_rescaling R m l k P Q a y i _
      (ltac:(by rewrite distance)) ik coeff b.
    rewrite -/v distance in scaled; apply: le_trans scaled _.
    have scale : d^+k = d^+(k-i)%N*d^+i by rewrite -exprD subnK.
    have cancel : M*(2*s*d^+k)/d^+i = (M*2*s)*d^+(k-i)%N.
      rewrite scale.
      have -> : M*(2*s*(d^+(k-i)%N*d^+i)) = ((M*2*s)*d^+(k-i)%N)*d^+i by ring.
      by rewrite mulfK ?gt_eqF ?exprn_gt0.
    rewrite cancel -[leRHS]mulrA.
    apply: (@ler_wpM2l R _ (ler0n R l)).
    rewrite -[leRHS]mulr1.
    apply: (@ler_wpM2l R _ (mulr_ge0 (mulr_ge0 (ltW M0) (ler0n R 2)) (ltW s0))).
    exact: exprn_ile1 _ (ltW d0) d_one.
  have total0 : 0 <= l%:R*(M*2) := mulr_ge0 (ler0n R l) (mulr_ge0 (ltW M0) (ler0n R 2)).
  apply/eqP; rewrite -(@inner_norm_eq0 R Y _ (@euclidean_inner_productP R l) v).
  rewrite eq_le (inner_norm_nonnegative (@euclidean_inner_productP R l) v) andbT.
  rewrite leNgt; apply/negP=> positive.
  pose K := l%:R*(M*2).
  have denom0 : 0 < 1+K.
    by apply: lt_le_trans (ltr01 : (0 < (1:R))) _; rewrite lerDl.
  have small_s : 0 < N l v/(1+K) := divr_gt0 positive denom0.
  have impossible : N l v <= K*(N l v/(1+K)) := estimate _ small_s.
  have cross := @ler_wpM2r R _ (ltW denom0) _ _ impossible.
  rewrite -[in leRHS]mulrA divfK ?gt_eqF // in cross.
  have impossible_le : N l v+N l v*K <= 0+N l v*K.
    by rewrite add0r [in leRHS]mulrC; move: cross; rewrite mulrDr mulr1.
  by move: impossible_le; rewrite lerD2r leNgt positive.
have same i : (i <= k)%N -> polynomial_taylor_coefficient P i a = polynomial_taylor_coefficient Q i a.
  move=> ik; apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (can_inj (@sform_to_homK R E Y i)); apply: hom_ext=> z.
  pose e := @symmetric_divided_basis_vector R E m (@coordinate_basis R m) i.
  pose basis := symmetric_divided_basis (@pchar_num R) (@coordinate_basisP R m) i.
  have zero_hom : @sform_to_hom R E Y i 0 = 0 := linear0 _.
  have basis_zero j :
      hom_as_linear (sform_to_hom (D i)) (e j) = hom_as_linear (sform_to_hom (0 : S_m E Y i)) (e j).
    rewrite !hom_as_linearE zero_hom hom_zeroE sform_to_homE -sform_homogeneousE /e symmetric_divided_basis_vectorE.
    exact: divided_zero ik j.
  exact (basis_linear_ext basis
    (hom_as_linear (sform_to_hom (D i))) (hom_as_linear (sform_to_hom 0)) basis_zero z).
apply: polynomial_function_ext=> z.
have reconstruct : z = a+(z-a) by rewrite addrC subrK.
rewrite reconstruct (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y P k a (z-a) degree_P)
  (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y Q k a (z-a) degree_Q).
by apply: eq_bigr=> i _; rewrite same ?leq_ord.
Qed.

End ApproximatePolynomialUniqueness.
