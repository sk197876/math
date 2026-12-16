(** Kolasiński, Lemma 9.21. Apply the relative height bound to the
    cylinder in Definition 9.8 and return to the original weight. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness NormMetricContinuity RealNormUP
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground
  LipschitzUP
  MeasureUP MeasureBasic MeasureRestriction MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureAlmostUP MeasureAlmostBasic MeasureUpperIntegralNonnegative
  RestrictedUpperIntegral MeasureBoundGraphEquivalence PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP TopologicalBorel TotalScalarLpUP EuclideanLebesgueDimensions EuclideanBallVolume RealPower ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import ApproximationStatement MultiplePoints MatchingMetric.
From Menne2012 Require Import ProjectionPairGeometry Lemma57Geometry Lemma57HeightStatement HeightMeasurability.
From MK2 Require Import HeightCylinderGeometry Section8LemmaSetting DecayExcess DecayRelativeHeightFinal ComparisonSquaredHeightIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightPhi.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation M := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (U : set (X n)) (V : set (Loc U) -> \bar R) (H : set (X n)).
Variables (r s L eta Gamma : R) (A Dv : set (X k)) (f : X k -> M) (v : X k -> X l).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation C t h := (menne_cylinder T (0:X n) t h%:E).
Local Notation D := (@metric_closed_ball R (X k) (0:X k) s).
Local Notation U0 := (mk2_8_2_U0 T r r%:E).
Local Notation V0 := (@allard_local_open_restrict R n k U U0 V).
Local Notation mu := (local_varifold_weight V).
Local Notation mu0 := (local_varifold_weight V0).
Local Notation cut := (C s s).
Local Notation height z := (N l (q z-v (p z))).
Local Notation d2 := (real_total_integrand (fun z => (height z)^+2)).
Local Notation base := (measure_restrict Leb (D `&` A)).
Local Notation distance := (fun x : X k => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation deficit := (Leb (D `\` A)).

Theorem mk2_9_21_relative_height_phi :
  (0 < Q)%N -> 0 < s -> s <= r -> 0 <= Gamma -> mk2_8_2_projections T p q ->
  allard_local_varifold V -> allard_local_varifold V0 -> U0 `<=` U -> (mu0 setT < +oo)%E ->
  D `<=` Dv -> mu0 (C r r `\` H) = 0%E ->
  is_metric_lipschitz_bound A f L ->
  (forall x y, D x -> D y -> mdist (v x) (v y) <= mdist x y) ->
  (deficit <= (eta*omega*s^+k)%:E)%E ->
  @menne2012_5_7_8_height_conclusion R k l Q T p q j A f mu0 H r L r%:E i eta Gamma ->
  (@mk2_9_8_phi R k l U T (0%R:X n) s V p q Dv v <=
    (Gamma*Q%:R*real_power s (- (k.+2%:R/2)))%:E *
      (total_scalar_lp_norm base (2:R)%:E distance + extended_positive_power deficit (1/2+(k%:R)^-1)))%E.
Proof.
move=> Q0 s0 sr Gamma0 frame is_V is_V0 sub_U finite_V0 domain null_H lip_f lip_v holes menne.
have r0 := lt_le_trans s0 sr.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_mu0 := allard_local_weight_is_measure is_V0.
have open_U0 := @mk2_8_2_U0_open R k l T r r%:E.
have regular_mu0 := allard_local_weight_borel_regular open_U0 is_V0.
have borel_mu0 B := @allard_local_weight_borel_measurable R n k U0 V0 B is_V0.
have projections := mk2_8_2_projections_menne frame.
have coord a t h z := @menne_cylinder_projections R k l T p q projections a z t h.
have coordinates t h z : C t h z <-> N k (p z) <= t /\ N l (q z) <= h.
  by rewrite coord subr0 lee_fin.
have cut_inside : cut `<=` C r r.
  move=> z /coordinates[hz1 hz2]; apply/coordinates; split; exact: le_trans _ sr.
have cut_U0 : cut `<=` U0 := subset_trans cut_inside (@mk2_8_2_cylinder_U0 R k l T r r%:E r0).
have cut_large : cut `<=` menne_cylinder T (j (0:X k)) s r%:E.
  rewrite (lin0 (hom_linear j)); move=> z /coordinates[hz1 hz2].
  by apply/coordinates; split=> //; exact: le_trans hz2 sr.
have cut_H : mu0 (cut `\` H) = 0%E.
  apply: (@measure_null_subset R (X n) mu0 measure_mu0 _ (C r r `\` H) _ null_H).
  by move=> z [Cz Hz]; split=> //; exact: cut_inside.
have cylinder_eq : @mk2_closed_cylinder R n k T (0:X n) s s = cut.
  apply/seteqP; split=> z; rewrite /mk2_closed_cylinder /menne_cylinder /mkset lee_fin;
    by rewrite -[- (set_val T : Hom (E n) (E n))]scaleN1r hom_addE hom_scaleE scaleN1r hom_of_linearE.
have projected z : cut z -> D (p z).
  move=> /coordinates[hz _].
  by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have cut_eq : @mk2_9_8_graph_cylinder R k l U T (0:X n) s p Dv = cut.
  rewrite /mk2_9_8_graph_cylinder cylinder_eq; apply/seteqP; split=> z.
  - by move=> [[_ Cz] _].
  by move=> Cz; split; [split; first exact: sub_U z (cut_U0 z Cz)|exact: domain _ (projected z Cz)].
have cut_closed : closed cut := @menne_cylinder_closed R k l T p q projections 0 s s.
have cut_measured := borel_mu0 cut (closed_borel_set cut_closed).
have cut_finite := le_lt_trans (@measure_mono R (X n) mu0 measure_mu0 cut setT (subsetT _)) finite_V0.
have origin : D (0:X k) by rewrite /metric_closed_ball /mkset mdistxx ltW.
have contracts := menne_projection_contract (mk2_8_2_projections_menne frame).
have Lipschitz_height z w : cut z -> cut w -> `|height z-height w| <= 2*mdist z w.
  move=> Cz Cw.
  have norm_change := @real_norm_change_bound R (E l) (N l) (inner_norm_real_norm (IP l)) (q z-v (p z)) (q w-v (p w)).
  apply: le_trans norm_change _.
  have parts : (q z-v (p z))-(q w-v (p w)) = (q z-q w)-(v (p z)-v (p w)).
    by rewrite !opprB (addrC (v (p w)) (-q w)) addrACA (addrC (-v (p z)) (v (p w))).
  rewrite parts.
  apply: le_trans (inner_norm_triangle (IP l) (q z-q w) (-(v (p z)-v (p w)))) _.
  rewrite inner_normN -(linB (hom_linear q)) mulr_natl mulr2n inner_metric_distanceE.
  apply: lerD (contracts (z-w)).2 _.
  have lp := lip_v (p z) (p w) (projected z Cz) (projected w Cw).
  rewrite !inner_metric_distanceE -(linB (hom_linear p)) in lp.
  exact: le_trans lp (contracts (z-w)).1.
have height_bound z : cut z -> 0 <= height z <= s+(s+N l (v 0)).
  move=> Cz; rewrite inner_norm_nonnegative; apply: le_trans (inner_norm_triangle (IP l) _ _) _.
  rewrite inner_normN; apply: lerD ((coordinates s s z).1 Cz).2 _.
  have height_from_origin := lip_v (p z) 0 (projected z Cz) origin.
  rewrite !inner_metric_distanceE subr0 in height_from_origin.
  have sum := inner_norm_triangle (IP l) (v (p z)-v 0) (v 0).
  rewrite subrK in sum; apply: le_trans sum _.
  exact: lerD (le_trans height_from_origin ((coordinates s s z).1 Cz).1) (lexx _).
have bound0 := addr_ge0 (ltW s0) (addr_ge0 (ltW s0) (inner_norm_nonnegative (IP l) (v 0))).
have [w integral] := @mk2_comparison_squared_height_subset_integral R (X n) mu0 cut (fun z => height z) 2 _
  measure_mu0 borel_mu0 cut_measured cut_finite (@ler0n R 2) bound0 height_bound Lipschitz_height.
have measured_height := @menne_height_restricted_lipschitz_measurable R (X n) mu0 cut (fun z => height z) 2
  measure_mu0 borel_mu0 (@ler0n R 2) Lipschitz_height.
have nonnegative : (0 <= measure_subset_upper_integral mu0 cut d2)%E.
  apply: (@measure_upper_integral_nonnegative R (X n) mu0 measure_mu0).
  apply: (@measure_almost_everywhere_mono R (X n) mu0 measure_mu0 _ _ _
    (measure_almost_everywhere_true measure_mu0)).
  move=> z _; case: (pselect (cut z))=> Cz.
  - exists ((height z)^+2)%:E; split; last by rewrite lee_fin sqr_ge0.
    apply/partial_function_zero_extension_graph; left; split; first exact Cz.
    by rewrite real_total_integrand_graph.
  exists 0%E; split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right.
have own_integral : measure_subset_upper_integral mu0 cut d2 = w%:E :=
  measure_upper_integral_unique (measure_upper_integral_specification _ _) integral.2.1.
have w0 : 0 <= w by move: nonnegative; rewrite own_integral lee_fin.
have height_ineq := @mk2_9_21_normalised_height_bound R k l Q T p q mu0 H cut r s L eta Gamma r%:E A f v w
  Q0 s0 sr Gamma0 frame measure_mu0 regular_mu0 finite_V0 cut_large cut_H lip_f lip_v holes menne
  cut_measured w0 measured_height integral.
have weight_eq : mu0 = measure_restrict mu U0.
  by apply: funext=> B; rewrite allard_local_open_restrict_weight /measure_restrict setIC.
have U0_measured := @allard_local_weight_borel_measurable R n k U V U0 is_V (open_borel_set open_U0).
have height_eq : measure_subset_upper_integral mu0 cut d2 = measure_subset_upper_integral mu cut d2.
  rewrite weight_eq /measure_subset_upper_integral (@restricted_upper_integral_zero_extension R (X n) mu measure_mu U0 _ U0_measured).
  apply: measure_upper_integral_graph_equivalent=> z a.
  case: (pselect (U0 z))=> hz.
  - exact: (@partial_function_zero_extension_on (X n) (extended_real_line R) 0 U0 _ z a hz).
  have off : ~ cut z by move=> Cz; exact: hz (cut_U0 z Cz).
  by rewrite (@partial_function_zero_extension_off (X n) (extended_real_line R) 0 U0 _ z a hz)
    (@partial_function_zero_extension_off (X n) (extended_real_line R) 0 cut d2 z a off).
by rewrite /mk2_9_8_phi cut_eq -height_eq.
Qed.

End DecayRelativeHeightPhi.
