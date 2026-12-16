(** Isakov (1987), proof of Theorem 2, pp. 284–285.
    Use the Whitney partition to extend the polynomial family and
    its differentials. The top differential is locally Hölder
    continuous with the original power modulus. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP SymmetricForms
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor
  ContinuousMultilinearUP ContinuousMultilinearSealed
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormHigherDifferentialUP NormClassHigherUP NormClassHigherFields
  NormHigherDifferentialConstant NormHigherSymmetricFormUP
  InnerNearestUP UniformFunctionNormUP PartitionDerivativeBoundsUP PartitionDerivativeBoundsLaws
  EuclideanPartitionBallCoverUP EuclideanPartitionFamilyUP EuclideanSmoothPartition
  WhitneyModulusUP WhitneyNearestCenters WhitneyExtensionFunction
  WhitneyFormBridge WhitneyExtensionInduction WhitneyBoundaryEstimate WhitneyOverlapGeometry
  RealPower RealPowerDivision RealPowerContinuity RealPowerExponentOrder
  ContinuousMultilinearNorm NormSuccessorContractionBound NormHigherDifferentialFields
  NormDifferentialConvexBound InnerClosedBallConvex MetricClosedBalls InnerNormInequalities
  NormClassOneLocalLipschitz NormRegularity NormClassHigherFirst
  EuclideanPartitionOverlapNeighborhood NormClassHigherDerivative RealPowerSuccessor.
From Isakov1987 Require Import HolderWhitneyHigherEstimate HolderWhitneyBoundary HolderWhitneyPairEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HolderWhitneyExtension.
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
Variable k : nat.
Variable A : set X.
Variable P : X->PolynomialFunction (R_n R m) Y.


Definition isakov_2_holder_top_field (F : X -> Z k) (alpha : R) :=
  forall a : X, exists r C : R, 0 < r /\ 0 <= C /\
    forall x y : X, N (x-a) < r -> N (y-a) < r ->
      @ZN k (F x-F y) <= C*real_power (N (x-y)) alpha.

Theorem isakov_2_holder_whitney_extension (alpha J delta : R) :
  0 < alpha < 1 -> 0 <= J -> 0 < delta ->
  is_whitney_jet_family NY k P A ->
  (forall B, B `<=` A -> forall t, 0 < t < delta ->
    (whitney_modulus NY k P B t <= (J*real_power t alpha)%:E)%E) ->
  exists (g : X -> Y) (F : X -> Z k),
    norm_class_higher N NY ev ZN setT g k /\
    (forall x, has_norm_higher_differential N ev ZN setT g k x (F x)) /\
    isakov_2_holder_top_field F alpha /\
    forall a, A a -> forall i, (i<=k)%N ->
      is_norm_higher_differential_form N ev ZN setT g i a (polynomial_taylor_coefficient (P a) i a).
Proof.
move=> alpha_range J0 delta0 [hA [hdeg hmodulus]] power_modulus.
have [alpha0 alpha1] := andP alpha_range.
have hZk := continuous_multilinear_norm_is_norm hNY (@hZ k).
case: (pselect (A !=set0))=>[hne|hempty]; last first.
- have hA0 : forall a, ~ A a by move=>a ha; apply: hempty; exists a.
  pose w := @constant_higher_form R Z (0 : Z 0%N) k.
  exists (fun _=>0),(fun _=>w); split.
  + exact: (norm_class_infinity_constant hN hNY hZ (@whitney_whole_space_interior R m) 0 k).
  split.
  + move=>x; exact: (@norm_higher_differential_constant R (R_n R m) Y N NY hN hNY Z ev ZN hZ setT
      (@whitney_whole_space_interior R m) 0 0 (linear0 _) k x I).
  split.
  + move=> a; exists 1,0; split; first exact ltr01.
    split; first exact: lexx.
    by move=> x y _ _; rewrite subrr (real_seminorm_zero hZk.1) mul0r.
  + by move=>a ha; exfalso; exact: (hA0 a ha).
have [xi hxi] := choice (whitney_nearest_point_exists hA hne).
pose hNs := @scalar_absolute_value_norm R.
pose W i := (@ContinuousMultilinear.space R i _ _ _ _ hN hNs).
pose ew i := (@ContinuousMultilinear.evaluation R i _ _ _ _ hN hNs).
pose WN i := (@ContinuousMultilinear.norm R i _ _ _ _ hN hNs).
have hW : forall i, is_continuous_multilinear_space N (fun t : R^o=>`|t|) (ew i) (WN i).
  by move=>i; exact: (ContinuousMultilinear.laws i hN hNs).
have [Dmu [bounds [V [_ [hBounds [hBV partition]]]]]] := federer_smooth_partition_exists hW.
pose Phi := [set (~` A : set X)].
pose U := \bigcup_(O in Phi) O.
have U_open := whitney_union_open hA.
have Phi_open : forall O, Phi O -> open O by move=>O ->; exact: closed_openC.
have [S [sigma [v [hS [hfamily [_ hv]]]]]] := partition Phi Phi_open.
have hV0 : forall i, 0<=V i.
  apply: (partition_derivative_bounds_nonnegative (exprn_ge0 _ (ler0n _ _)) _ hBV)=>i.
  exact: (uniform_function_norm_nonnegative (hBounds i)).
have [DP [hDP hDPd]] := whitney_polynomial_fields_exist hNY hZ.
pose g := whitney_extension P xi hfamily.
have smooth_off j := whitney_extension_class_off hNY hZ hW P xi hfamily hA j.
have [DU [hDU hDUc]] := norm_class_higher_fields hN hNY hZ (smooth_off k.+1).
have hDU_low i : (i<=k)%N -> forall x, U x -> has_norm_higher_differential N ev ZN U g i x (DU i x).
  move=> ik; exact: hDU i (leq_trans ik (leqnSn k)).
have hDUc_low i : (i<=k)%N -> norm_class_zero N (@ZN i) U (DU i).
  move=> ik; exact: hDUc i (leq_trans ik (leqnSn k)).
pose F := @whitney_field R m Y Z A P DP DU k.
have smooth_global := whitney_extension_class_higher hNY hZ hW hA hne hdeg hxi hS hV0 hv hDP hDPd
  hmodulus hDU_low hDUc_low.
have forms_global := whitney_extension_boundary_forms hNY hZ hW hA hne hdeg hxi hS hV0 hv hDP hDPd hmodulus hDU_low.
have actual_global x : has_norm_higher_differential N ev ZN setT g k x (F x).
  exact: (whitney_field_differential hNY hZ hW hA hne hdeg hxi hS hV0 hv hDP hDPd hmodulus hDU_low (leqnn k) x).
exists g,F; split; first exact smooth_global.
split; first exact actual_global.
split; last by move=> a Aa i ik; exact: forms_global a i Aa ik.
have U_eq : U=(~` A).
  by apply/seteqP; split=> x; [move=> [O ->]|move=> away; exists (~` A)].
have F_on x : A x -> F x=DP (P x) k x by exact: whitney_field_on.
have F_off x : U x -> F x=DU k x by exact: whitney_field_off.
have [contraction [_ [contraction_bound contraction_eval]]] :=
  @continuous_multilinear_successor_contraction_unit_bound R k (R_n R m) Y N NY hN Z ev ZN hZ.
have derive_top z : U z -> exists L : Hom (R_n R m) (Z k),
    has_norm_differential N (@ZN k) U F z L /\
    forall v, @ZN k (L v)<=@ZN k.+1 (DU k.+1 z)*N v.
  move=> Uz.
  have [L [D_L eval_L]] := norm_higher_differential_field_step_elim hN
    (hDU k (leqnSn k)) (hDU k.+1 (leqnn k.+1) z Uz).
  exists L; split.
  - exact: (norm_differential_domain_agreement hN (fun u Uu => esym (F_off u Uu)) D_L).
  move=> u.
  have -> : L u=contraction (DU k.+1 z) u.
    by apply: (continuous_multilinear_extensional (hZ k))=>w; rewrite eval_L contraction_eval.
  exact: contraction_bound.
pose radius := Num.min (1/4) (delta/6).
have radius0 : 0 < radius by rewrite /radius lt_min !divr_gt0 ?ltr0n.
pose M j := @whitney_nearest_constant R m k V j.
have M0 j := whitney_nearest_constant_nonnegative m k hV0 j.
pose C j := M j*(J*real_power 6 alpha).
have C0 j : 0 <= C j := mulr_ge0 (M0 j) (mulr_ge0 J0 (real_power_nonnegative _ _)).
have boundary b x : A b -> N (x-b)<radius -> @ZN k (F x-F b)<=(M k+1)*(J*real_power 6 alpha)*real_power (N (x-b)) alpha.
  move=> Ab near; rewrite (F_on b Ab).
  have estimate := @isakov_2_whitney_top_field_at_boundary R m Y NY hNY Z ev ZN hZ W ew WN hW A hA hne k P hdeg xi hxi
    S sigma v hS hfamily V hV0 hv DP hDP hDPd DU hDU_low alpha J delta alpha0 J0 power_modulus b x Ab near.
  exact estimate.
have higher z : 0 < N (z-xi z) < radius ->
    @ZN k.+1 (DU k.+1 z) <= C k.+1 / real_power (N (z-xi z)) (1-alpha).
  move=> /andP[d0 d_radius].
  pose d := N (z-xi z).
  have Uz : U z.
    rewrite U_eq => Az.
    have small := inner_nearest_minimal_law (hxi z) Az.
    by rewrite subrr inner_norm0 leNgt d0 in small.
  have Ab := inner_nearest_member_law (hxi z).
  have /andP[quarter delta6] : (d < 1/4) && (d < delta/6) by move: d_radius; rewrite /radius lt_min.
  have bound_delta : 6*d<delta by move: delta6; rewrite ltr_pdivlMr ?ltr0n // mulrC.
  have six_d0 : 0 < 6*d by rewrite mulr_gt0 ?ltr0n.
  have above := @power_modulus (A `&` @metric_closed_ball R X (xi z) 2) (fun u hu => hu.1) (6*d)
    (andb_true_intro (conj six_d0 bound_delta)).
  have one := @isakov_2_whitney_extension_above_degree R m Y NY hNY Z ev ZN hZ W ew WN hW A hA hne k P hdeg xi hxi
    S sigma v hS hfamily V hV0 hv DP hDP hDPd (xi z) z (J*real_power (6*d) alpha) (DU k.+1 z)
    Ab Uz (ltW quarter) (mulr_ge0 J0 (real_power_nonnegative _ _)) above (hDU k.+1 (leqnn _) z Uz).
  have exponent : alpha+(1-alpha) = 1 by rewrite addrC subrK.
  have combine : d=real_power d alpha*real_power d (1-alpha).
    by rewrite -real_power_add_exponents_positive // exponent real_power_one_exponent ?ltW.
  rewrite (real_power_product _ (ler0n R 6) (ltW d0)) -/d -/M in one.
  have -> : C k.+1 / real_power d (1-alpha) =
      M k.+1*(J*(real_power 6 alpha*real_power d alpha))/d.
    pose p := real_power d alpha.
    pose q := real_power d (1-alpha).
    have p0 := real_power_strictly_positive alpha d0.
    have cancel_power : p/d=q^-1.
      by rewrite {1}combine invfM mulrA mulfV ?mul1r ?lt0r_neq0.
    have factor : M k.+1*(J*(real_power 6 alpha * p))/d = (M k.+1*(J*real_power 6 alpha)) * (p/d) by ring.
    by rewrite -/p -/q factor cancel_power /C.
  exact one.
have away z : 0 < N (z-xi z) < radius -> exists L : Hom (R_n R m) (Z k),
    has_norm_differential N (@ZN k) (~` A) F z L /\ forall u,
      @ZN k (L u)<=C k.+1/real_power (N (z-xi z)) (1-alpha)*N u.
  move=> positive.
  have Uz : U z.
    rewrite U_eq=> Az.
    have small := inner_nearest_minimal_law (hxi z) Az.
    by have [d0 _] := andP positive; rewrite subrr inner_norm0 leNgt d0 in small.
  have [L [actual bound]] := derive_top z Uz.
  exists L; split; first by rewrite -U_eq.
  move=> u; exact: (le_trans (bound u) (@ler_wpM2r R (N u) (real_seminorm_nonnegative hN.1 u) _ _ (higher z positive))).
move=>a; case: (pselect (A a))=> [Aa|outside].
- exists (radius/8),(2*((M k+1)*(J*real_power 6 alpha))*real_power 3 alpha+C k.+1).
  have b0 : 0 <= (M k+1)*(J*real_power 6 alpha) :=
    mulr_ge0 (addr_ge0 (M0 k) ler01) (mulr_ge0 J0 (real_power_nonnegative 6 alpha)).
  split; first by rewrite divr_gt0 ?ltr0n.
  split.
  - have left0 : 0 <= 2*((M k+1)*(J*real_power 6 alpha))*real_power 3 alpha :=
      mulr_ge0 (mulr_ge0 (ler0n R 2) b0) (real_power_nonnegative 3 alpha).
    exact (addr_ge0 left0 (C0 k.+1)).
  exact: (@isakov_2_whitney_top_field_pair_bound R m (Z k) (@ZN k) hZk A xi F alpha radius
    ((M k+1)*(J*real_power 6 alpha)) (C k.+1) hxi a Aa alpha_range radius0 b0 (C0 k.+1) boundary away).
have Ua : U a by rewrite U_eq.
pose H i := (@ContinuousMultilinear.space R i (R_n R m) (Z k) N (@ZN k) hN hZk).
pose eh i := (@ContinuousMultilinear.evaluation R i (R_n R m) (Z k) N (@ZN k) hN hZk).
pose HN i := (@ContinuousMultilinear.norm R i (R_n R m) (Z k) N (@ZN k) hN hZk).
have hH i : is_continuous_multilinear_space N (@ZN k) (eh i) (HN i) := ContinuousMultilinear.laws i hN hZk.
have off_top z : U z -> has_norm_higher_differential N ev ZN U g k z (F z).
  move=> Uz; rewrite (F_off z Uz).
  exact: (hDU k (leqnSn k) z Uz).
have actual_class := @norm_class_higher_derivative_field R k 1 (R_n R m) Y N NY hN hNY Z ev ZN hZ
  H eh HN hH U g F (ltac:(by rewrite addn1; exact: smooth_off)) off_top.
have actual_one := (@norm_class_higher_first R (R_n R m) (Z k) N (@ZN k) hN hZk H eh HN hH U F).1 actual_class.
have [L [d [L0 [d0 [dom lip]]]]] :=
  @norm_class_one_local_lipschitz R (R_n R m) (Z k) N (@ZN k) hN hZk U F a Ua actual_one.
exists (Num.min d (1/2)),L; split; first by rewrite lt_min d0 divr_gt0 ?ltr01 ?ltr0n.
split; first exact: ltW L0.
move=> x y hx hy.
move: hx hy; rewrite !lt_min=> /andP[xd xh] /andP[yd yh].
apply: le_trans (lip x y xd yd) _.
apply: (@ler_wpM2l R L (ltW L0)).
have xy := real_seminorm_triangle hN.1 (x-a) (a-y).
have eq_xy : x-a+(a-y)=x-y by rewrite addrA subrK.
rewrite eq_xy (real_seminorm_subtract hN.1 a y) in xy.
have xy1 : N (x-y) <= 1.
  apply: le_trans xy _.
  have half : (1/2:R)+1/2 = 1 by field.
  have bound := lerD (ltW xh) (ltW yh).
  by rewrite half in bound.
have xy0 := real_seminorm_nonnegative hN.1 (x-y).
have order := @real_power_exponent_order_below_one R (N (x-y)) alpha 1 xy0 xy1 alpha0 (ltW alpha1).
by rewrite (@real_power_one_exponent R _ xy0) in order.
Qed.

End HolderWhitneyExtension.
