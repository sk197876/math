(** Kolasiński, Lemma 10.7. On the ball of radius s, the
    nearest-point estimate from 9.13 gives the required height
    bound for the uncut comparison selected in 9.25. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP Hom Bilinear MetricSubsetBackground MetricClosedBalls
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction
  MeasureSubsetIntegral MeasureIntegralUP RestrictedIntegralIdentity SummableRealFunctionUP
  ExtendedPositivePower PartialFunctionUP PartialFunctionBasic InnerNormInequalities NormMetricContinuity.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity PositiveReachClosed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess DecayComparisonFrame
  ComparisonSquaredHeightIntegral DecayApproximateHeightFromBeta DecayComparisonGeometryData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateHeightAtScale.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (v f : X m -> X l) (s L G : R).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation mu := (local_varifold_weight V).
Local Notation B := (@metric_closed_ball R (X n) 0 s).
Local Notation S := (A `&` B).
Local Notation Cyl := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation M := ((fun x : X m => (j x+i (f x) : X n)) @` setT).
Local Notation beta := (@mk2_9_8_beta R m l U T (0:X n) s V M).
Local Notation C := (@mk2_9_8_nearest_cylinder R m l U T (0:X n) s M).
Local Notation E_C := (measure_subset_upper_integral mu C (partial_function_total
  (fun z : X n => extended_positive_power (federer1959_distance M z) 2))).
Local Notation D x := (N m x < 3*s/2).
Local Notation height z := (N l (q z-v (p z))).

Theorem mk2_10_7_actual_comparison_height :
  open U -> allard_local_varifold V -> mk2_8_2_projections T p q ->
  0 < s <= 1 -> B `<=` U -> (mu B < +oo)%E -> 0 <= L -> 0 <= G ->
  measure_measurable H A -> (forall E, (H (A `&` E) <= mu E)%E) ->
  @mk2_9_13_comparison_geometry R m l T p s v f M ->
  beta \is a fin_num -> fine beta <= G*s^+k.+2 ->
  (forall x y, D x -> D y -> N l (v x-v y) <= L*N m (x-y)) ->
  exists w : R, is_measure_subset_integral H S (real_total_integrand (fun z => (height z)^+2)) w%:E /\
    w <= ((1+L)*G)^+2*s^+(m+2*k.+1).
Proof.
move=> open_U is_V frame /[dup] radius /andP[s0 _] B_U finite_B L0 G0 measured_A dominates
  [agreement [reach nearest]] beta_finite cap slope.
have measure_mu := allard_local_weight_is_measure is_V.
have regular_mu := allard_local_weight_borel_regular open_U is_V.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have borel_H F := @borel_regular_borel_measurable R (X n) H measure_H
  (@hausdorff_measure_borel_regular R (X n) m) F.
have measured_S : measure_measurable H S.
  have closed_B := @metric_closed_ball_closed R (X n) 0 s.
  exact: (@measure_measurable_intersection R (X n) H measure_H A B measured_A
    (borel_H B (closed_borel_set closed_B))).
have finite_S := le_lt_trans (dominates B) finite_B.
have radius_of z : B z -> N n z <= s.
  by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have B_Cyl : B `<=` Cyl.
  move=> z Bz.
  have [tangent normal] := @mk2_cylinder_projection_nonexpansion R n m T (z-0).
  have z_s : N n (z-0) <= s by rewrite subr0; exact: radius_of z Bz.
  split; [exact: le_trans tangent z_s | exact: le_trans normal z_s].
have B_C : B `<=` C.
  move=> z Bz.
  have [unique _ _] := nearest z (B_Cyl z Bz).
  split; last exact unique.
  by split; [exact: B_U z Bz|exact: B_Cyl z Bz].
have closest z : B z -> federer1959_unp M z /\ D (p (federer1959_nearest_point M z)).
  move=> Bz; have [present _ base] := nearest z (B_Cyl z Bz).
  by split.
have closed_M : closed M.
  apply: federer1959_4_2_positive_reach_closed.
  apply: lt_le_trans _ reach.
  by rewrite lte_fin mulr_gt0 ?ltr0n.
have nonempty : M !=set0 by exists (j 0+i (f 0)); exists 0.
have [_ [_ [_ [_ [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have graph y : M y -> D (p y) -> q y=v (p y).
  move=> [x _ <-].
  rewrite (linD (hom_linear p)) (linD (hom_linear q)) pj qi pi0 qj0 addr0 add0r.
  move=> xs; exact: agreement x (ltW xs).
have finite_C : (E_C < +oo)%E.
  case: (ltP E_C (+oo%E))=> // infinite.
  have mass_infinite : E_C = +oo%E by apply/le_anti/andP; rewrite infinite leey.
  have weight_pos : (0 < (s^-m.+2)%:E)%E by rewrite lte_fin invr_gt0 exprn_gt0.
  by move: beta_finite; rewrite /mk2_9_8_beta /mk2_9_8_normalised_excess
    mass_infinite (gt0_muley weight_pos).
have scaled_cap : (@mk2_9_8_normalised_excess R s m.+2 E_C <= (G*s^+k.+2)%:E)%E.
  change (beta <= (G*s^+k.+2)%:E)%E.
  by rewrite -{1}(fineK beta_finite) lee_fin.
have contracts := menne_projection_contract (mk2_8_2_projections_menne frame).
have base_ball z (Bz : B z) : N m (p z) <= s := le_trans (contracts z).1 (radius_of z Bz).
have expand : s < 3*s/2.
  rewrite ltr_pdivlMr ?ltr0n //.
  by rewrite [s*2]mulrC ltr_pM2r ?ltr_nat.
have base z (Bz : B z) : D (p z) := le_lt_trans (base_ball z Bz) expand.
have zero : D 0 by rewrite inner_norm0 (lt_trans s0 expand).
pose guard := s+L*s+N l (v 0).
have guard0 : 0 <= guard := addr_ge0 (addr_ge0 (ltW s0) (mulr_ge0 L0 (ltW s0)))
  (inner_norm_nonnegative (IP l) (v 0)).
have bounded z : S z -> 0 <= height z <= guard.
  move=> [_ Bz]; rewrite inner_norm_nonnegative; apply: le_trans (inner_norm_triangle (IP l) (q z) (-(v (p z)))) _.
  rewrite inner_normN.
  have size := @inner_norm_triangle R (E l) _ (IP l) (v (p z)-v 0) (v 0).
  rewrite subrK in size.
  have lip := slope (p z) 0 (base z Bz) zero.
  rewrite subr0 in lip.
  have h := le_trans lip (ler_wpM2l L0 (base_ball z Bz)).
  have normal := le_trans (contracts z).2 (radius_of z Bz).
  by rewrite /guard -addrA; apply: lerD normal _; exact: le_trans size (lerD h (lexx _)).
have lip_height z w : S z -> S w -> `|height z-height w| <= (1+L)*mdist z w.
  move=> [_ Bz] [_ Bw].
  have change_norm := @real_norm_change_bound R (E l) (N l) (inner_norm_real_norm (IP l))
    (q z-v (p z)) (q w-v (p w)).
  apply: le_trans change_norm _.
  have eq : (q z-v (p z))-(q w-v (p w)) = (q z-q w)-(v (p z)-v (p w)).
    by rewrite !opprB (addrC (v (p w)) (-q w)) addrACA (addrC (-v (p z)) (v (p w))).
  rewrite eq.
  apply: le_trans (inner_norm_triangle (IP l) (q z-q w) (-(v (p z)-v (p w)))) _.
  rewrite inner_normN -(linB (hom_linear q)) mulrDl mul1r inner_metric_distanceE.
  apply: lerD (contracts (z-w)).2 _.
  have lip := slope (p z) (p w) (base z Bz) (base w Bw).
  rewrite -(linB (hom_linear p)) in lip.
  exact: le_trans lip (ler_wpM2l L0 (contracts (z-w)).1).
have [w integral] := @mk2_comparison_squared_height_subset_integral R (X n) H S
  (fun z => height z) (1+L) guard measure_H borel_H measured_S finite_S (addr_ge0 ler01 L0)
  guard0 bounded lip_height.
have measurable := ((@restricted_integral_zero_extension_iff R (X n) H measure_H S
  (real_total_integrand (fun z => (height z)^+2)) w%:E measured_S).2 integral).1.
exact: (@mk2_10_7_height_from_beta R m l k T p q mu A M C v s L G
  measure_mu regular_mu finite_B measured_A dominates radius L0 G0 frame closed_M nonempty
  B_C finite_C scaled_cap slope graph closest measurable).
Qed.

End DecayApproximateHeightAtScale.
