(** Menne (2009), 2.5, p. 256. Apply the isoperimetric
    inequality to the rectifiable restriction to an open
    ball. At almost every radius the boundary cost is
    bounded by the radial derivative of the mass. Integrate
    the resulting differential inequality for the root of
    the mass, as in the variant of Allard's 8.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact MetricSubsetBackground MetricDensities
  MeasureUP MeasureBasic MeasureRestriction MeasureSplit MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableLocal MeasureSupport MeasureSupportLaws RadonMeasureUP
  PartialFunctionUP LebesgueScalarMeasure RectifiableSetUP HausdorffMeasure NonnegativeSum
  RealPower RealPowerNaturalHausdorff RealCurveDerivativeUP ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalWeightRegularity
  AllardFirstVariationFunctional AllardLocalFirstVariation
  AllardSliceVariationStatement AllardSliceVariation AllardSuperlevelVariationOpen.
From Menne2009 Require Import DensityGrowthIsoperimetry RadialBallRectifiability RadialBallVariation
  RadialBallSmallness RadialBallDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDensityLowerBound.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation HK := (@hausdorff_measure R X k.+1).
Local Notation Leb := (@lebesgue_scalar_measure R).
Variable a : X.
Variable R0 : R.
Local Notation B := (metric_open_ball a).
Local Notation C := (metric_closed_ball a).
Local Notation U := (B R0).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n k.+1 U V).
Local Notation eta := (@allard_local_total_first_variation R n k.+1 U V).
Local Notation variation W := (@total_first_variation R n k.+1 W).
Local Notation density phi :=
  [set x : X | exists2 z, partial_function_graph (metric_density k.+1 phi) x z & (1 <= z)%E].
Local Notation kR := (k.+1%:R : R).
Local Notation root w := (real_power w kR^-1).
Variables (gamma epsilon : R).

Theorem menne2009_2_5_radial_density_growth (c : nat -> R) (E : nat -> set X) :
  0 < gamma -> 0 < epsilon < gamma^-1 ->
  (forall W : set GB -> \bar R, let phi := varifold_weight W in
    is_rectifiable_varifold W -> (phi setT < +oo)%E -> (variation W setT < +oo)%E ->
    (phi (density phi) <= gamma%:E * extended_positive_power (phi setT) kR^-1 * variation W setT)%E) ->
  allard_local_varifold V ->
  (forall K : set X, compact K -> K `<=` U -> (eta K < +oo)%E) ->
  (forall i, 0 < c i) -> (forall i, E i `<=` U) ->
  (forall i, measure_measurable HK (E i)) ->
  (forall i K, compact K -> K `<=` U -> is_measure_m_rectifiable HK k.+1 (E i `&` K)) ->
  (forall A : set L, V A = nonnegative_sum [set: nat]
    (fun i => ((c i)%:E * @set_varifold R n k.+1 (E i) (inc @` A))%E)) ->
  measure_almost_everywhere_on mu U (density mu) -> measure_support mu a ->
  (forall t, 0 < t < R0 ->
    (eta (C t) <= epsilon%:E * extended_positive_power (mu (C t)) (1-kR^-1))%E) ->
  forall r, 0 < r < R0 -> (((((gamma^-1-epsilon)/kR)*r)^+k.+1)%:E <= mu (C r))%E.
Proof.
move=> gamma0 eps_range iso is_V finite_eta c0 E_U meas_E rect_E representation density_mu centre small
  r /andP [r0 rR].
have measure_mu := allard_local_weight_is_measure is_V.
have measure_eta := allard_local_total_first_variation_is_measure is_V.
have open_B s := @metric_open_ball_open R X a s.
have eps0 := ltW (andP eps_range).1.
pose s := (r+R0)/2.
pose K := C s.
have rs : r < s by rewrite /s; lra.
have sR : s < R0 by rewrite /s; lra.
have compact_C t := @euclidean_closed_metric_ball_compact R n a t.
have K_U : K `<=` U by move=> x hx; exact: le_lt_trans hx sR.
have B_K t : t <= r -> B t `<=` K.
  by move=> tr x hx; exact: ltW (lt_le_trans hx (le_trans tr (ltW rs))).
have C_int t : t <= r -> C t `<=` interior K.
  move=> tr x hx.
  have in_ball : B s x := le_lt_trans hx (le_lt_trans tr rs).
  apply: (filterS (fun y hy => ltW hy) _).
  exact: open_nbhs_nbhs (conj (open_B s) in_ball).
have [measure_K radon_K] := allard_3_1 (allard_local_base_cut_varifold is_V (compact_C s) K_U).
have finite_K : (mu K < +oo)%E.
  have h := radon_compact_finite radon_K (compact_C s).
  by rewrite allard_local_base_cut_weight setIid in h.
have finite_r : mu (B r) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  exact: le_lt_trans (measure_mono measure_mu (B_K _ (lexx r))) finite_K.
pose F t := fine (mu (B (Num.min r t))).
have [finite_mass [F0 [F_mono [local_derivative diff_ae]]]] :=
  @menne2009_2_5_radial_mass_differentiable R X mu a r measure_mu finite_r.
have F_E t : t <= r -> F t = fine (mu (B t)).
  by move=> tr; rewrite /F minC min_l.
have positive t : 0 < t < r -> 0 < F t.
  move=> /andP [t0 tr]; rewrite F_E ?ltW // -lte_fin (fineK (finite_mass _ (ltW tr))).
  have h := (measure_support_positive_neighborhood measure_mu (measure_support_specification mu) a).1 centre.
  exact: h (B t) (open_B t) (ltac:(by rewrite /metric_open_ball /= mdistxx)).
have closed_meas t : 0 < t < R0 -> measure_measurable eta (C t).
  move=> _; rewrite -[C t]setCK; apply: measure_measurable_complement.
  exact: (@slice_local_variation_measurable R n k.+1 U V (~` C t) is_V
    (closed_openC (@metric_closed_ball_closed R X a t))).
have exponent w : 0 <= w -> real_power w (1-kR^-1) = (root w)^+k.
  move=> w0.
  case: (posnP k)=> [->|k0]; first by rewrite invr1 subrr real_power_zero_exponent expr0.
  have kr0 : 0 < kR by rewrite ltr0n.
  have kinv0 : 0 < kR^-1 by rewrite invr_gt0.
  have k0R : 0 < (k%:R : R) by rewrite ltr0n.
  have identity : kR^-1*k%:R = 1-kR^-1.
    have count : (k%:R : R) = kR-1 by rewrite mulrSr addrK.
    by rewrite [k%:R in LHS]count mulrBr mulr1 mulVf ?gt_eqF.
  by rewrite -real_power_natural_exponent ?real_power_nonnegative //
    real_power_positive_iterate ?identity.
have restricted_ae : measure_almost_everywhere_on Leb [set t | 0 < t < r] [set t |
    exists v b, has_real_curve_derivative F t v /\
      F t <= gamma*root (F t)*b /\ b <= epsilon*(root (F t))^+k+v].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _ diff_ae).
  move=> t [v [_ diff]] tr.
  have [t0 tr'] := andP tr.
  have tR : 0 < t < R0 by rewrite t0 (lt_trans tr' rR).
  have tin := C_int t (ltW tr').
  have B_int : B t `<=` interior K by move=> x hx; exact: tin x (ltW hx).
  pose W := @allard_local_base_cut R n k.+1 U
    (allard_superlevel_varifold V (fun x : X => (-N (x-a) : R^o)) (-t)) K.
  have [rect_W weight_W] := @menne2009_2_5_radial_cut_rectifiable R n k.+1 U V a t K c E
    is_V (compact_C s) K_U B_int c0 E_U meas_E
    (fun i => rect_E i K (compact_C s) K_U) representation.
  have derivative := (local_derivative _ _ tr').1 diff.
  have total_bound := @menne2009_2_5_radial_ball_variation R n k.+1 U V a t v K t0
    (open_B R0) is_V finite_eta (compact_C s) K_U (compact_C t) tin
    (fun u ut => finite_mass _ (le_trans ut (ltW tr'))) derivative.
  have measure_var := total_first_variation_is_measure rect_W.1.
  have open_bound := @menne2009_2_5_radial_open_variation R X mu eta a k R0 epsilon t
    measure_mu measure_eta eps0 tR (finite_mass _ (ltW tr')) closed_meas small.
  have mass_W : varifold_weight W setT = (F t)%:E.
    by rewrite weight_W /measure_restrict setIT F_E ?ltW // (fineK (finite_mass _ (ltW tr'))).
  have finite_var : variation W setT \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_var _)); apply: le_lt_trans total_bound _.
    have eta_fin : eta (B t) \is a fin_num.
      rewrite (ge0_fin_numE (measure_nonnegative measure_eta _)).
      exact: le_lt_trans (measure_mono measure_eta (B_K _ (ltW tr'))) (finite_eta _ (compact_C s) K_U).
    by rewrite -(fineK eta_fin) -EFinD ltey.
  have same_density : varifold_weight W (density (varifold_weight W)) = varifold_weight W setT.
    rewrite weight_W.
    have null : (measure_restrict mu (B t)) (~` density (measure_restrict mu (B t))) = 0%E.
      apply: (measure_null_subset measure_mu _ density_mu)=> x [Bx not_density].
      split; first exact: lt_trans Bx (lt_trans tr' rR).
      move=> [z dz z1]; apply: not_density; exists z=> //.
      exact: (@metric_density_open_restrict_graph R X k.+1 mu (B t) x z (open_B t) Bx).2 dz.
    have measure_W := measure_restrict_is_measure measure_mu (B t).
    set D := density (measure_restrict mu (B t)).
    have whole_cover : setT `<=` D `|` (~` D).
      by move=> x _; case: (pselect (D x))=> hx; [left | right].
    apply/le_anti/andP; split.
    - exact: (@measure_mono R X _ measure_W D setT (subsetT D)).
    - have h := @measure_binary_cover R X _ measure_W setT D (~` D) whole_cover.
      by rewrite null adde0 in h.
  have mass_fin : (varifold_weight W setT < +oo)%E by rewrite mass_W ltey.
  have var_fin : (variation W setT < +oo)%E by rewrite -(fineK finite_var) ltey.
  have isoper := iso W rect_W mass_fin var_fin.
  exists v, (fine (variation W setT)); split=> //; split.
  - by move: isoper; rewrite same_density mass_W -(fineK finite_var) /extended_positive_power -!EFinM lee_fin.
  - have h := le_trans total_bound (leeD open_bound (lexx _)).
    rewrite -(fineK finite_var) in h.
    have mE : mu (B t) = (F t)%:E.
      by move: mass_W; rewrite weight_W /measure_restrict setIT.
    by rewrite mE /extended_positive_power -!EFinM -EFinD lee_fin
      (exponent (F t) (F0 t)) in h.
have bound := @menne2009_2_5_density_growth_from_restrictions R k F r gamma epsilon r0 gamma0 eps_range
  F0 F_mono positive restricted_ae.
have B_C : B r `<=` C r by move=> x hx; exact: ltW hx.
apply: le_trans _ (measure_mono measure_mu B_C).
by rewrite -(fineK finite_r) lee_fin -(F_E _ (lexx r)).
Qed.

End RadialDensityLowerBound.
