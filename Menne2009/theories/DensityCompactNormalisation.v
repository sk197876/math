(** Menne (2009), proof of 2.6, pp. 256–257. Rescale
    the ball to the unit ball by x ↦ (x − a)/r as in
    Allard's 8.4. The mass scales by r^{-k}, the total
    first variation by at most r^{1-k}, and the lower
    density and radial mass estimates retain their
    constants. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RealPower RealPowerNaturalHausdorff
  ExtendedPositivePower PositiveRadiusFiniteApproximation PositiveRadiusLowerApproximation.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalFirstVariation
  AllardLocalVarifoldSimilarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityCompactNormalisation.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation origin := (0%R : R_n R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight U V := (@local_varifold_weight R n k U V).
Local Notation variation U V := (@allard_local_total_first_variation R n k U V).
Local Notation den V := [set x : X | (1 <= lower_metric_density k (local_varifold_weight V) x)%E].
Local Notation p := (1-k%:R^-1 : R).
Let unit_ball : set X := @metric_open_ball R X origin 1%R.
Local Notation U1 := unit_ball.

Local Lemma menne2009_2_6_scaling_power (m : nat) (x r : R) :
  0 <= x -> 0 < r ->
  real_power (x*r^+m.+1) (1-m.+1%:R^-1) = real_power x (1-m.+1%:R^-1)*r^+m.
Proof.
move=> x0 r0.
have power0 : 0 <= r^+m.+1 by rewrite exprn_ge0 ?ltW.
rewrite real_power_product //.
suff -> : real_power (r^+m.+1) (1-m.+1%:R^-1) = r^+m by [].
clear power0; case: m=> [|m]; first by rewrite invr1 subrr real_power_zero_exponent expr0.
have positive : 0 < 1-m.+2%:R^-1 :> R by rewrite subr_gt0 invf_lt1 ?ltr0n // ltr1n.
rewrite -[r^+m.+2](@real_power_natural_exponent R r m.+2 (ltW r0)).
rewrite real_power_positive_iterate ?ltr0n ?ltW //.
have -> : (m.+2%:R * (1-m.+2%:R^-1) : R) = m.+1%:R.
  by rewrite mulrBr mulr1 mulfV ?pnatr_eq0 // mulrSr addrK.
by rewrite real_power_natural_exponent ?ltW.
Qed.

Theorem menne2009_2_6_normalise (a : X) (r M b c : R) (V : set (L (metric_open_ball a r)) -> \bar R) :
  let U := metric_open_ball a r in
  (0 < k)%N -> 0 < r -> 0 <= M -> 0 <= b ->
  allard_local_varifold V -> measure_almost_everywhere_on (weight U V) U (den V) ->
  (weight U V U < (M*r^+k)%:E)%E ->
  (variation U V U <= (b*real_power (M*r^+k) p)%:E)%E ->
  (forall t, 0 < t < r -> ((c*t^+k)%:E <= weight U V (metric_closed_ball a t))%E) ->
  exists W : set (L U1) -> \bar R,
    [/\ allard_local_varifold W, measure_almost_everywhere_on (weight U1 W) U1 (den W),
      (weight U1 W U1 < M%:E)%E, (variation U1 W U1 <= (b*real_power M p)%:E)%E &
      forall t, 0 < t < 1 -> ((c*t^+k)%:E <= weight U1 W (@metric_closed_ball R X origin t))%E].
Proof.
move=> U k0 r0 M0 b0 is_V den_V mass_V var_V radial_V.
pose q := r^-1.
have q0 : 0 < q by rewrite invr_gt0.
have qr : q*r = 1 by rewrite mulVf ?gt_eqF.
have qr_k : q^+k*r^+k = 1 by rewrite -exprMn qr expr1n.
pose f := allard_similarity q a.
have f_a : f a = 0 by rewrite /f /allard_similarity subrr scaler0.
have distance (x y : X) : mdist (f x : X) (f y : X) = q * mdist x y :=
  allard_similarity_distance a q0 x y.
have scale_lt (u t : R) : (q*u < t) = (u < r*t).
  by rewrite -(ltr_pM2l r0) mulrA (mulrC r q) qr mul1r.
have scale_le (u t : R) : (q*u <= t) = (u <= r*t).
  by rewrite -(ler_pM2l r0) mulrA (mulrC r q) qr mul1r.
have image_U (x : X) : U1 (f x) <-> U x.
  rewrite /unit_ball /U /metric_open_ball /= -f_a distance scale_lt mulr1; exact: iff_refl.
have pre_U1 : f @^-1` U1 = U by apply/seteqP; split=> x /image_U.
have open_U1 : open U1 := @metric_open_ball_open R X origin 1.
pose W := allard_local_similarity image_U V.
have is_W := allard_local_similarity_varifold q0 image_U open_U1 is_V.
have scaling A : weight U1 W A = ((q^+k)%:E * weight U V (f @^-1` A))%E :=
  allard_local_similarity_weight image_U V A.
have scale_images A : weight U1 W (f @` A) = ((q^+k)%:E * weight U V A)%E.
  have pre_image : f @^-1` (f @` A) = A.
    apply/seteqP; split=> y; last by move=> Ay; exists y.
    move=> [x Ax equal]; have cancel_f := allard_similarityK a q0.
    by move: equal=> /(congr1 (allard_similarity_inverse q a)); rewrite !cancel_f=> <-.
  by rewrite scaling pre_image.
have power_positive : 0 < q^+k by rewrite exprn_gt0.
have lower_density x : den V x -> den W (f x).
  move=> hx.
  apply: positive_radius_lower_approximate_bound=> e e0.
  have [d [d0 below]] := @positive_radius_lower_finite_approximation R
    (metric_ball_density k (weight U V) x) 1 e hx e0.
  exists (q*d); split; first by rewrite mulr_gt0.
  move=> t /andP [t0 tq].
  have rt0 : 0 < r*t by rewrite mulr_gt0.
  have rtd : r*t < d by move: tq; rewrite -(ltr_pM2l r0) mulrA (mulrC r q) qr mul1r.
  have eq_density := @allard_similarity_ball_density R n k q a q0
    (weight U V) (weight U1 W) x (r*t) rt0 scale_images.
  rewrite mulrA qr mul1r in eq_density.
  have near : 0 < r*t < d by rewrite rt0 rtd.
  exact (eq_ind_r (fun v : \bar R => is_true (((1-e)%:E <= v)%E)) (below _ near) eq_density).
exists W; split=> //.
- have null : weight U V (f @^-1` (U1 `\` den W)) = 0%E.
    apply: (measure_null_subset (allard_local_weight_is_measure is_V) _ den_V).
    by move=> x [inside outside]; split; [exact: (image_U x).1 inside | move=> good; apply: outside; exact: lower_density x good].
  by rewrite /measure_almost_everywhere_on scaling null mule0.
- rewrite scaling pre_U1.
  have compare : ((q^+k)%:E * (M*r^+k)%:E)%E = M%:E by rewrite -EFinM mulrCA qr_k mulr1.
  by rewrite -compare lte_pmul2l ?lte_fin.
- have h := allard_local_similarity_variation q0 image_U open_U1 is_V open_U1.
  rewrite pre_U1 in h; apply: le_trans h _.
  have coeff0 : (0 <= (q^+k/q)%:E)%E by rewrite lee_fin divr_ge0 ?ltW.
  apply: le_trans (lee_wpmul2l coeff0 var_V) _.
  have power_scale := menne2009_2_6_scaling_power k.-1 M0 r0.
  rewrite prednK // in power_scale.
  rewrite -EFinM lee_fin power_scale.
  have q_power : q^+k = q^+k.-1*q by rewrite -exprSr prednK.
  have product : q^+k/q*r^+k.-1 = 1.
    by rewrite q_power mulfK ?gt_eqF // -exprMn qr expr1n.
  have -> : q^+k/q*(b*(real_power M p*r^+k.-1)) =
      (b*real_power M p)*(q^+k/q*r^+k.-1) by ring.
  by rewrite product mulr1.
- move=> t /andP [t0 t1].
  have pre_C : f @^-1` @metric_closed_ball R X origin t = metric_closed_ball a (r*t).
    apply/seteqP; split=> y; rewrite /metric_closed_ball /= -f_a distance scale_le; exact: id.
  have rt : 0 < r*t < r by rewrite mulr_gt0 //= -[X in _ < X]mulr1 ltr_pM2l.
  rewrite scaling pre_C.
  apply: le_trans _ (lee_wpmul2l _ (radial_V _ rt)); last by rewrite lee_fin ltW.
  rewrite -EFinM lee_fin exprMn.
  have -> : q^+k*(c*(r^+k*t^+k)) = c*(q^+k*r^+k)*t^+k by ring.
  by rewrite qr_k mulr1.
Qed.

End DensityCompactNormalisation.
