(** Isakov (1987), proof of Theorem 2, pp. 284–285.
    The top Whitney differential has the prescribed Hölder
    modulus at a point of the closed jet set. Use the same
    nearest-point estimates as in Federer 3.1.14. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP SymmetricForms
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearZero
  NormDifferentialUP NormClassOneUP NormHigherDifferentialUP NormHigherDifferentialFields
  NormHigherDifferentialUnique NormHigherDifferentialLocal NormClassHigherUP NormClassHigherFields
  NormClassHigherDerivative NormHigherSymmetricFormUP
  InnerNearestUP MetricClosedBalls EuclideanClosedBallCompact
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionBallCoverUP
  EuclideanPartitionFamilyUP EuclideanPartitionOverlapNeighborhood
  WhitneyModulusUP WhitneyNearestCenters WhitneyOverlapGeometry WhitneyExtensionFunction
  WhitneyFormBridge WhitneyBoundaryEstimate WhitneyExtensionInduction.
From Federer Require Import RealPower RealPowerContinuity InnerNormInequalities
  Graded GradedDegree SymmetricFormSum PolynomialTaylorTransform PolynomialTaylorTerms PolynomialTaylorCoefficients
  PolynomialTaylorTermContinuity RefinedJetRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HolderWhitneyBoundary.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variable Y : lmodType R.
Variable NY : Y->R.
Hypothesis hNY : is_real_norm NY.
Variable Z : nat->lmodType R.
Variable ev : forall i, {ffun 'I_i->R_n R m}->Hom (Z i) Y.
Variable ZN : forall i, Z i->R.
Hypothesis hZ : forall i, is_continuous_multilinear_space N NY (@ev i) (@ZN i).
Variable W : nat->lmodType R.
Variable ew : forall i, {ffun 'I_i->R_n R m}->Hom (W i) R^o.
Variable WN : forall i, W i->R.
Hypothesis hW : forall i, is_continuous_multilinear_space N (fun t : R^o=>`|t|) (@ew i) (@WN i).
Variable A : set X.
Hypothesis hA : closed A.
Hypothesis hne : A !=set0.
Variable k : nat.
Variable P : X->PolynomialFunction (R_n R m) Y.
Hypothesis hdeg : forall a, A a -> (polynomial_degree (P a)<=k)%N.
Variable xi : X->X.
Hypothesis hxi : forall s, is_inner_nearest (@euclidean_inner_productP R m) s A (xi s).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation h := (federer_cover_radius Phi).
Variable S : set X.
Variables (sigma : X->R) (v : X->X->R).
Hypothesis hS : is_federer_partition_ball_cover Phi S.
Hypothesis hfamily : is_euclidean_partition_family ew WN Phi S sigma v.
Variable V : nat->R.
Hypothesis hV0 : forall i, 0<=V i.
Hypothesis hV : forall s, S s -> forall i x (z : W i), U x ->
  has_norm_higher_differential N ew WN U (v s) i x z -> @WN i z<=V i/(h x)^+i.
Variable DP : PolynomialFunction (R_n R m) Y->forall i, X->Z i.
Hypothesis hDP : forall Q i x u, @ev i u (DP Q i x)=polynomial_taylor_coefficient Q i x [tuple u j | j<i].
Hypothesis hDPd : forall (Q : PolynomialFunction (R_n R m) Y) i x,
  has_norm_higher_differential N ev ZN (fun _=>True) Q i x (DP Q i x).
Hypothesis hmodulus : forall B : set X, B `<=` A -> compact B -> forall e : R, 0<e ->
  exists delta : R, 0<delta /\ forall d, 0<d -> d<=delta -> (whitney_modulus NY k P B d<=e%:E)%E.
Local Notation g := (whitney_extension P xi hfamily).
Local Notation C a := (A `&` metric_closed_ball a 2).
Variable DU : forall i, X->Z i.
Hypothesis hDU : forall i, (i<=k)%N -> forall x, U x ->
  has_norm_higher_differential N ev ZN U g i x (DU i x).
Hypothesis hDUc : forall i, (i<=k)%N -> norm_class_zero N (@ZN i) U (DU i).


Variables (alpha J delta : R).
Hypothesis alpha0 : 0 < alpha.
Hypothesis J0 : 0 <= J.
Hypothesis delta0 : 0 < delta.
Hypothesis power_modulus : forall B, B `<=` A -> forall t, 0 < t < delta ->
  (whitney_modulus NY k P B t <= (J*real_power t alpha)%:E)%E.
Local Notation field := (@whitney_field R m Y Z A P DP DU).
Local Notation top := (field k).
Local Notation estimate_constant := ((@whitney_nearest_constant R m k V k+1)*(J*real_power 6 alpha)).
Local Notation radius := (Num.min (1/4) (delta/6)).

Theorem isakov_2_whitney_top_field_at_boundary (a x : X) :
  A a -> N (x-a) < radius ->
  @ZN k (top x-DP (P a) k a) <= estimate_constant*real_power (N (x-a)) alpha.
Proof.
move=> Aa near.
have [near_quarter near_delta] : N (x-a) < 1/4 /\ N (x-a) < delta/6 by move: near; rewrite lt_min=> /andP.
have N0 := real_seminorm_nonnegative hN.1 (x-a).
have hZk := continuous_multilinear_norm_is_norm hNY (@hZ k).
have M0 := whitney_nearest_constant_nonnegative m k hV0 k.
have estimate0 : 0 <= estimate_constant := mulr_ge0 (addr_ge0 M0 ler01)
  (mulr_ge0 J0 (real_power_nonnegative _ _)).
have theta_small : 6*N (x-a) < delta.
  by move: near_delta; rewrite ltr_pdivlMr ?ltr0n // mulrC.
have curvature : forall t, 0 < t -> t <= 6*N (x-a) ->
    (whitney_modulus NY k P (C a) t <= (J*real_power (6*N (x-a)) alpha)%:E)%E.
  move=> t t0 cap.
  have cap_t := @power_modulus (C a) (fun u hu => hu.1) t
    (andb_true_intro (conj t0 (le_lt_trans cap theta_small))).
  apply: le_trans cap_t _.
  rewrite lee_fin.
  exact: (@ler_wpM2l R J J0 _ _ (@real_power_monotone R t (6*N (x-a)) alpha (ltW t0) cap alpha0)).
have J_power0 := mulr_ge0 J0 (real_power_nonnegative (6*N (x-a)) alpha).
have equal_constant :
    (@whitney_nearest_constant R m k V k+1)*(J*real_power (6*N (x-a)) alpha) =
    estimate_constant*real_power (N (x-a)) alpha.
  rewrite (real_power_product _ (ler0n R 6) N0); ring.
rewrite -equal_constant.
have [xa|different] := eqVneq x a.
- rewrite xa /whitney_field; case: pselect=> [a_in|a_out]; last exact: False_rect _ (a_out Aa).
  rewrite subrr (real_seminorm_zero hZk.1).
  rewrite xa in J_power0.
  exact: mulr_ge0 (addr_ge0 M0 ler01) J_power0.
have dist_pos : 0 < N (x-a) by rewrite inner_norm_gt0 subr_eq0.
have DP_constant (a' : X) : A a' -> DP (P a') k x=DP (P a') k a.
  move=> Aa'.
  apply: (continuous_multilinear_extensional (hZ k))=> u.
  rewrite !hDP.
  have degree := hdeg Aa'.
  have bounded : grade_bounded (S_star_grading (R_n R m) Y) (polynomial_to_forms (P a')) k.+1.
    exact: (grade_bounded_mono (degree : ((polynomial_degree (P a')).+1<=k.+1)%N)
      (@graded_degree_bound R _ (S_star_grading (R_n R m) Y) (polynomial_to_forms (P a')))).
  have location : a+(x-a)=x by rewrite addrC subrK.
  pose j : 'I_k.+1 := ord_max.
  rewrite -{1}location {1}/polynomial_taylor_coefficient
    (symmetric_taylor_coefficient_translation (@pchar_num R) a (x-a) bounded (ltnSn k))
    /taylor_coefficient (bigD1 j) //=.
  have leftover :
    \sum_(i < k.+1 | ((k <= i)%N && (i != j)))
      symmetric_taylor_term k (polynomial_taylor_coefficient (P a') i a) (x-a) = 0.
    apply: big1=> i /andP[ki different_i].
    exfalso.
    have same : i=j.
      apply: val_inj=> /=; apply/eqP.
      have ik : (i<=k)%N by move: (ltn_ord i); rewrite ltnS.
      by rewrite eqn_leq ik ki.
    by rewrite same eqxx in different_i.
  rewrite leftover addr0.
  change (symmetric_taylor_term k (polynomial_taylor_coefficient (P a') k a) (x-a) [tuple u i | i<k] =
    polynomial_taylor_coefficient (P a') k a [tuple u i | i<k]).
  rewrite (symmetric_taylor_term_tuple_value (leqnn k)) cat_empty_tuple_cast.
  by rewrite subnn fact0 invr1 scale1r.
case: (pselect (A x))=> Ax.
- rewrite /whitney_field; case: pselect=> [x_in|x_out]; last exact: False_rect _ (x_out Ax).
  have hx2 : N (x-a)<=2 by lra.
  have scaling : N (x-a)<=6*N (x-a) by rewrite mulrC; exact: ler_peMr N0 (ler1n R 6).
  have cap := curvature _ dist_pos scaling.
  rewrite -(DP_constant a Aa); cbn.
  have estimate := whitney_point_estimate hNY hZ hDP (leqnn k) Aa Ax hx2 J_power0 cap.
  rewrite subnn expr0 fact0 mulr1 divr1 in estimate.
  apply (le_trans estimate).
  have coefficient : (1:R) <= whitney_nearest_constant m k V k+1 by lra.
  have cap_product := @ler_wpM2r R _ J_power0 _ _ coefficient.
  by rewrite mul1r in cap_product.
have Ux : U x by exists (~` A).
rewrite /whitney_field; case: pselect=> [x_in|x_out]; first exact: False_rect _ (Ax x_in).
cbn.
have [dist_nearest0 [dist_nearest_le _]] := whitney_nearest_geometry hne hxi Aa Ux (ltW near_quarter).
have t0 : 0 < 6*N (x-xi x) by rewrite mulr_gt0 ?ltr0n.
have t_le : 6*N (x-xi x) <= 6*N (x-a) := ler_wpM2l (ler0n R 6) dist_nearest_le.
have b0 : 0 < 2*N (x-a) by rewrite mulr_gt0 ?ltr0n.
have b_le : 2*N (x-a) <= 6*N (x-a) by apply: (@ler_wpM2r R (N (x-a)) N0); rewrite ler_nat.
have first := whitney_nearest_estimate hNY hZ hW hA hne hdeg hxi hS hV0 hV hDP hDPd (leqnn k) Aa Ux
  (ltW near_quarter) J_power0 (curvature _ t0 t_le) (hDU (leqnn k) Ux).
have second := whitney_nearest_point_estimate hNY hZ hne hdeg hxi hDP (leqnn k) Aa Ux
  (ltW near_quarter) J_power0 (curvature _ b0 b_le).
rewrite subnn expr0 fact0 mulr1 divr1 in second.
rewrite subnn expr0 mulr1 in first.
rewrite -(DP_constant a Aa).
have split_value : DU k x-DP (P a) k x =
    (DU k x-DP (P (xi x)) k x)+(DP (P (xi x)) k x-DP (P a) k x)
  by rewrite addrA subrK.
rewrite split_value.
apply: le_trans (real_seminorm_triangle hZk.1 _ _) _.
by rewrite mulrDl mul1r; exact: lerD first second.
Qed.

End HolderWhitneyBoundary.
