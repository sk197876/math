(** Isakov (1987), Section 3, p. 285, for the linear modulus.
    The Whitney extension of the selected jet has a linear local
    bound on its highest derivative at each point of the compact set.
    The bound uses the estimates in the proof of Federer 3.1.14. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP MetricClosedBalls SymmetricQuotient SymmetricForms SymmetricDividedMonomials
  HomogeneousPolynomialFunctions PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorDegree
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed NormDifferentialUP NormHigherDifferentialUP NormHigherDifferentialUnique
  NormHigherDifferentialLocal NormClassHigherUP NormClassHigherFields NormHigherSymmetricFormUP
  NormHigherDifferentialConstant InnerNearestUP UniformFunctionNormUP PartitionDerivativeBoundsUP
  PartitionDerivativeBoundsLaws EuclideanPartitionBallCoverUP EuclideanPartitionFamilyUP EuclideanPartitionOverlapNeighborhood EuclideanSmoothPartition
  WhitneyModulusUP WhitneyNearestCenters WhitneyOverlapGeometry WhitneyExtensionFunction WhitneyFormBridge
  WhitneyExtensionInduction WhitneyBoundaryEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma isakov_top_polynomial_coefficient_constant (R : realType) (E Y : lmodType R)
    (Q : PolynomialFunction E Y) (r : nat) (x y : E) :
  (polynomial_degree Q <= r)%N -> polynomial_taylor_coefficient Q r x = polynomial_taylor_coefficient Q r y.
Proof.
move=> degree_Q.
pose A := @polynomial_taylor_coefficient_map R E Y Q r.
have zero_degree : polynomial_degree A = 0%N.
  apply/eqP; rewrite -leqn0.
  apply: leq_trans (@polynomial_taylor_coefficient_degree R (@pchar_num R) E Y Q r) _.
  by rewrite leqn0 subn_eq0.
rewrite -!(@polynomial_taylor_coefficient_mapE R (@pchar_num R) E Y Q r) -/A.
rewrite !polynomial_degree_representation zero_degree !big_ord_recl !big_ord0 !addr0.
by rewrite /sform_polynomial_value /symmetric_divided_vector_power fact0 invr1 !scale1r
  /symmetric_vector_power /=.
Qed.

Section LinearWhitneyExtension.
Variable R : realType.
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.
Variable Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> E} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space N NY (@ev i) (@ZN i).
Variables (r : nat) (A : set X) (P : X -> PolynomialFunction E Y) (M target : R).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation K a := (A `&` metric_closed_ball a 2).
Local Notation HD g B i x z := (has_norm_higher_differential N ev ZN B g i x z).
Local Notation modulus := (@whitney_modulus R n Y NY r P).

Theorem isakov_2_whitney_extension_with_top_growth :
  is_whitney_jet_family NY r P A -> 0 < M -> 0 < target ->
  (forall D, D `<=` A -> forall t, 0 < t < target -> (modulus D t <= (M*t)%:E)%E) ->
  exists g : X -> Y,
    [ /\ norm_class_higher N NY ev ZN setT g r,
      (forall a, A a -> forall i, (i <= r)%N ->
        is_norm_higher_differential_form N ev ZN setT g i a (polynomial_taylor_coefficient (P a) i a)) &
      forall a, A a -> forall z, HD g setT r a z ->
      exists c radius : R, 0 < radius /\ forall x w, HD g setT r x w -> N (x-a) < radius ->
        @ZN r (w-z) <= c*N (x-a) ].
Proof.
move=> [closed_A [degree modulus_zero]] M0 target0 linear_modulus.
case: (pselect (A !=set0))=>[nonempty|empty]; last first.
- exists (fun _=>0); split.
  + exact: (norm_class_infinity_constant hN hNY hZ (@whitney_whole_space_interior R n) 0 r).
  + by move=> a Aa; exfalso; apply: empty; exists a.
  + by move=> a Aa; exfalso; apply: empty; exists a.
have [xi nearest] := choice (whitney_nearest_point_exists closed_A nonempty).
pose hNs := @scalar_absolute_value_norm R.
have hW : forall i, is_continuous_multilinear_space N (fun t : R^o => `|t|)
    (@ContinuousMultilinear.evaluation R i _ _ _ _ hN hNs) (@ContinuousMultilinear.norm R i _ _ _ _ hN hNs).
  by move=> i; exact: (ContinuousMultilinear.laws i hN hNs).
have [Dmu [G [V [_ [hG [hGV partition]]]]]] := federer_smooth_partition_exists hW.
have ho : forall T, Phi T -> open T by move=> T ->; exact: closed_openC.
have [S [sigma [v [cover [family [_ derivative_bounds]]]]]] := partition Phi ho.
have V0 : forall i, 0 <= V i.
  apply: (partition_derivative_bounds_nonnegative (exprn_ge0 _ (ler0n _ _)) _ hGV)=> i.
  exact: (uniform_function_norm_nonnegative (hG i)).
have [DP [DP_eval DP_diff]] := whitney_polynomial_fields_exist hNY hZ.
have [DU [DU_diff DU_cont]] := norm_class_higher_fields hN hNY hZ
  (whitney_extension_class_off hNY hZ hW P xi family closed_A r).
pose g := whitney_extension P xi family.
have forms a : A a -> forall i, (i <= r)%N ->
    is_norm_higher_differential_form N ev ZN setT g i a (polynomial_taylor_coefficient (P a) i a).
  move=> Aa i ir.
  exact: (whitney_extension_boundary_forms hNY hZ hW closed_A nonempty degree nearest cover V0 derivative_bounds
    DP_eval DP_diff modulus_zero DU_diff Aa ir).
have top_diff a : A a -> HD g setT r a (DP (P a) r a).
  move=> Aa; have [z [diff evaluated]] := forms a Aa r (leqnn r).
  have equal : z = DP (P a) r a.
    apply: (continuous_multilinear_extensional (hZ r))=> u.
    by rewrite evaluated DP_eval.
  by move: diff; rewrite equal.
have top_constant a x : A a -> DP (P a) r x = DP (P a) r a.
  move=> Aa; apply: (continuous_multilinear_extensional (hZ r))=> u.
  by rewrite !DP_eval (@isakov_top_polynomial_coefficient_constant R E Y (P a) r x a (degree a Aa)).
exists g; split.
- exact: (whitney_extension_class_higher hNY hZ hW closed_A nonempty degree nearest cover V0 derivative_bounds
    DP_eval DP_diff modulus_zero DU_diff DU_cont).
- exact: forms.
- move=> a Aa z diff_z.
  have equality_z := norm_higher_differential_unique hN hNY hZ diff_z (top_diff a Aa).
  pose radius := Num.min (1/4) (target/6).
  have radius0 : 0 < radius by rewrite /radius lt_min !divr_gt0 ?ltr0n.
  have radius_base : radius <= 1/4 by rewrite /radius ge_min lexx.
  have radius_target : radius <= target/6 by rewrite /radius ge_min lexx orbT.
  pose J := @whitney_nearest_constant R n r V r.
  have J0 : 0 <= J := @whitney_nearest_constant_nonnegative R n r V V0 r.
  exists ((6*J+2)*M), radius; split=> // x w diff_w close.
  case: (eqVneq x a)=> [at_a|different].
  + subst x; have -> := norm_higher_differential_unique hN hNY hZ diff_w diff_z.
    by rewrite !subrr (real_seminorm_zero (continuous_multilinear_norm_is_norm hNY (hZ r)).1) inner_norm0 mulr0.
  pose d := N (x-a).
  have d0 : 0 < d by rewrite /d inner_norm_gt0 subr_eq0.
  have d_quarter : d <= 1/4 := le_trans (ltW close) radius_base.
  have bound6 : 6*d < target.
    have strict : d < target/6 := lt_le_trans close radius_target.
    by move: strict; rewrite (@ltr_pdivlMr R 6 d target (ltr0n R 6)) mulrC.
  have d_target : d < target.
    have order : d <= 6*d by rewrite -[d in leLHS]mul1r ler_pM2r ?d0 ?ler1n.
    exact: le_lt_trans order bound6.
  have K_A : K a `<=` A by move=> y [].
  have linear t : 0 < t < target -> (modulus (K a) t <= (M*t)%:E)%E := linear_modulus _ K_A t.
  case: (pselect (A x))=> Ax.
  + have equality_w := norm_higher_differential_unique hN hNY hZ diff_w (top_diff x Ax).
    have quarter_le1 : (1/4:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
    have one_le2 : (1:R) <= 2 by rewrite ler1n.
    have d2 : d <= 2 := le_trans d_quarter (le_trans quarter_le1 one_le2).
    have result := whitney_point_estimate hNY hZ DP_eval (leqnn r) Aa Ax
      d2 (mulr_ge0 (ltW M0) (ltW d0))
      (linear d (andb_true_intro (conj d0 d_target))).
    rewrite subnn expr0 fact0 mulr1 divr1 in result.
    rewrite equality_z equality_w -(top_constant a x Aa).
    apply: le_trans result _.
    have constant : 1 <= 6*J+2.
      by apply: le_trans one_le2 _; rewrite addrC lerDl mulr_ge0 ?ler0n.
    rewrite -mulrA.
    by move: (@ler_wpM2r R _ (mulr_ge0 (ltW M0) (ltW d0)) _ _ constant); rewrite mul1r.
  + have Ux : U x by exists (~` A).
    have [nearest0 [nearest_le [_ _]]] := whitney_nearest_geometry nonempty nearest Aa Ux d_quarter.
    have open_domain : forall y, U y -> norm_domain_interior N U y := inner_open_norm_domain (whitney_union_open closed_A).
    have diff_off := (norm_higher_differential_open_restriction hN hNY hZ g (fun _ _=>I) open_domain Ux w).1 diff_w.
    have radius_near : 0 < 6*N (x-xi x) < target.
      apply/andP; split; first exact: mulr_gt0 (ltr0n R 6) nearest0.
      exact: le_lt_trans (@ler_wpM2l R 6 (ler0n R 6) _ _ nearest_le) bound6.
    have radius_two : 0 < 2*d < target.
      apply/andP; split; first exact: mulr_gt0 (ltr0n R 2) d0.
      have two_le_six : (2:R) <= 6 by rewrite (@ler_nat R 2 6).
      exact: le_lt_trans (@ler_wpM2r R d (ltW d0) _ _ two_le_six) bound6.
    have first := whitney_nearest_estimate hNY hZ hW closed_A nonempty degree nearest cover V0 derivative_bounds DP_eval DP_diff
      (leqnn r) Aa Ux d_quarter (mulr_ge0 (ltW M0) (ltW (andP radius_near).1)) (linear _ radius_near) diff_off.
    have second := whitney_nearest_point_estimate hNY hZ nonempty degree nearest DP_eval (leqnn r) Aa Ux d_quarter
      (mulr_ge0 (ltW M0) (ltW (andP radius_two).1)) (linear _ radius_two).
    rewrite subnn !expr0 !mulr1 in first second.
    rewrite fact0 divr1 in second.
    rewrite equality_z -(top_constant a x Aa).
    have sum := real_seminorm_triangle (continuous_multilinear_norm_is_norm hNY (hZ r)).1
      (w-DP (P (xi x)) r x) (DP (P (xi x)) r x-DP (P a) r x).
    rewrite addrA subrK in sum; apply: le_trans sum _.
    apply: le_trans (lerD first second) _.
    have nearby : M*(6*N (x-xi x)) <= M*(6*d).
      exact: (@ler_wpM2l R M (ltW M0) _ _ (@ler_wpM2l R 6 (ler0n R 6) _ _ nearest_le)).
    apply: le_trans (lerD (@ler_wpM2l R J J0 _ _ nearby) (lexx _)) _.
    have equal : J*(M*(6*d))+M*(2*d) = (6*J+2)*M*d by ring.
    by rewrite equal.
Qed.

End LinearWhitneyExtension.
