(** Kolasiński, Lemma 9.24. Substitute the comparison estimates
    for the canonical fibres and the same three Dirichlet solutions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP EuclideanHomOperator
  EuclideanRectangularAdjoint MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground MetricDensities
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP PartialFunctionUP EllipticSystemForms Distributions
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP LipschitzUP LipschitzBasic
  RealPower ExtendedPositivePower EuclideanBallVolume.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import VectorSobolevTrace EllipticOperators NegativeNorms DecayDirichletBallData
  DecayInterpolation DecayInterpolationMenne DecayMatchingBaseBall DecayMatchingHeightLp DecayComparisonDifferenceDirichlet
  DecayActualLipschitzGradient DecayHeightGradientAtScales DecayHeightFromComparisonNorms
  DecayExcess HeightCylinderGeometry Section8LemmaSetting Section8GradientL2 Section8TiltMeasures Section8HoleEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightLocalComparison.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation B d r := (@metric_closed_ball R (X d) 0 r).
Local Notation O d r := (@metric_open_ball R (X d) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Local Notation Rlp S j F := (finite_total_scalar_lp_norm (measure_restrict Leb S) (j:R)%:E F).
Local Notation Elp S j F := (total_scalar_lp_norm (measure_restrict Leb S) (j:R)%:E F).
Local Notation DD r := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) (U r) (hU r)).
Local Notation Act r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m l (U r) (hU r) 0 +oo).
Local Notation Sob r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Local Notation DData t := (@mk2_9_22_dirichlet_comparison_data R m l (U t) (hU t)).
Local Notation C4 := (@menne2012_5_7_8_height_constant R m*Q%:R).
Local Notation C5 := (4*Q%:R*(@mk2_9_22_interpolation_constant R m)).
Definition mk2_9_24_larger_comparison_gradient_norm (s : R) (u : X m -> X l) (G : X m -> H) :=
  Rlp (U (64*s)) 2 (fun x : X m => NH (G x-Du (4096*s) u x)).

Variables (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (r0 s gamma Lambda eps lambda lambda0 xi C1 C2 C3 C6 : R).
Variables (g v w u : X m -> X l) (F D Elarge : X m -> H) (dG : H -> Hom H R^o).
Local Notation a := (4096*s).
Local Notation b := (64*s).
Local Notation r := (32*s).
Local Notation mu := (local_varifold_weight V).
Local Notation cyl t h := (@mk2_closed_cylinder R n m T (0:X n) t h).
Local Notation Ca := (menne_cylinder T (0:X n) r0 r0%:E).
Local Notation bad := (menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
  (menne_local_tilt T V) Ca r0 gamma).
Local Notation A := (Ca `\` bad).
Local Notation X0 := (@mk2_8_2_X R m l mu p A Q).
Local Notation f := (@menne_3_15_f R m l mu p q A Q).
Local Notation Theta := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E].
Local Notation good := (B m s `&` X0).
Local Notation holes := (Leb (B m s `\` X0)).
Local Notation height := (fun x : X m => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation Diff D E0 := (fun x : X m => NH (D x-E0 x)).
Local Notation actual D := [set x : X m | has_norm_differential (N m) (N l) setT g x (D x)].
Local Notation len := (mk2_9_24_larger_comparison_gradient_norm s u Elarge).
Local Notation e v := (fun x : X m => N l (g x-v x)).
Local Notation psi P := (@mk2_9_8_psi R m l W T (0:X n) s V p (O m (8*s)) P).
Local Notation phi := (@mk2_9_8_phi R m l W T (0:X n) s V p q (O m (4*s)) v).

Theorem mk2_9_24_vertical_height_from_comparisons (S : DD b) (energy : R) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> s <= r0 -> 0 < eps ->
  0 <= Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
  ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
  mk2_8_2_projections T p q -> open W -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m W V W=0%E -> O n (4*r0) `<=` W ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g -> measure_measurable Leb X0 ->
  is_metric_lipschitz_bound X0 f Lambda -> is_metric_lipschitz_bound setT g Lambda ->
  (holes <= ((6:R)^+m*eps*s^+m)%:E)%E -> (mu (cyl s r0 `\` Theta) <= (eps*s^+m)%:E)%E ->
  DData r g v F dG -> DData b g w D dG -> Sob a g Elarge -> Sob a u (Du a u) ->
  measure_almost_everywhere (measure_restrict Leb (U a)) (actual Elarge) ->
  is_metric_lipschitz_bound (B m (2*s)) v Lambda -> is_metric_lipschitz_bound (B m (2*s)) w Lambda ->
  (forall x, B m (8*s) x -> @euclidean_operator_norm R m l (Du b w x) <= Lambda) ->
  (forall P : X m -> GA, (forall x y, B m s x -> proj (P x) y=y <->
      range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Du b w x)) y) ->
    fine (psi P) <= xi) ->
  (phi <= (C4*real_power s (- (m.+2%:R/2)))%:E *
    (Elp good 2 height + extended_positive_power holes (1/2+mR^-1)))%E ->
  0 <= C1 -> 0 <= C2 -> 0 <= C6 -> 0 <= xi ->
  (holes <= (C1*s^+m*xi^+2)%:E)%E ->
  is_elliptic_gradient_square (U b) (fun x => Dg x-Du a u x) energy ->
  energy <= C2*s^+m*xi^+2 ->
  (forall T0 : DD b, Act b dG Dg T0 -> ((s^-m)%:E * Neg b T0 <= (C3*xi^+2)%:E)%E) ->
  Act b dG Elarge S -> (0 <= Neg b S < +oo)%E ->
  Rlp (U b) 2 (Diff Elarge (Du b w)) <= 3*len ->
  s^-m.+1*Rlp (U s) 1 (e v) <= C6*(s^-m*(fine (Neg b S)+len^+2)) ->
  s^-m.+1*Rlp (U s) 1 (e w) <= C6*(s^-m*(fine (Neg b S)+len^+2)) ->
  let C := C4*(C5+1)*Num.max (Num.sqrt C1+1+3*Num.sqrt C2) (2*C6*(C3+C2)) in
  0 <= len /\ len^+2 <= C2*s^+m*xi^+2 /\
  (phi <= (C*(real_power lambda mR^-1+real_power lambda (- (1/2))*xi)*xi)%:E)%E.
Proof.
move=> dim Q0 s0 sr eps0 small Lambda_Q lower upper cap frame open_W integral_V stationary W_big centre f0 fibres barycentre
  meas_X lip_f lip_g hole_mass low left right Wbig Wlarge ordinary_big lip_v lip_w slope psi_bound height_bound
  C10 C20 C60 xi0 omitted energy_square energy_bound defect action finite_neg gradient means_s means_w.
have [P [tangent interpolate]] := @mk2_9_22_interpolation_of_comparison_pair R k l Q W V T p q g v w F D dG
  r0 s Lambda gamma eps lambda lambda0 dim Q0 s0 sr eps0 small Lambda_Q lower upper cap frame open_W integral_V stationary W_big
  centre f0 fibres barycentre meas_X lip_f lip_g hole_mass low left right lip_v lip_w slope.
have ball t : O m t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
rewrite (ball s) (ball r) in interpolate.
have dimension_sum : (m.+2%:R : R) = mR+2 by rewrite -addn2 natrD.
rewrite -dimension_sum in interpolate.
have [smooth_s [Wg [Wv [trace_s [_ [ordinary_s compare]]]]]] := left.
have [smooth_b [Wg_b [Ww [trace_b [stationary_b [ordinary_b _]]]]]] := right.
have [act [len_eq [grad0 [len0 grad_bound]]]] :=
  @mk2_9_24_comparison_gradient_and_action R m l g w u D Elarge dG s Lambda energy S
    s0 lip_g Wg_b Wbig Ww Wlarge ordinary_b ordinary_big action energy_square gradient.
have s2 : B m s `<=` B m (2*s).
  move=> x near; apply: le_trans near _.
  by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have [Lv [Lw _]] := @mk2_9_22_comparison_difference_dirichlet_data R k l s Lambda g v w F D dG
  s0 (metric_lipschitz_bound_restrict s2 lip_v) (metric_lipschitz_bound_restrict s2 lip_w)
  smooth_s smooth_b Wv Wg Ww Wg_b ordinary_s ordinary_b trace_s trace_b stationary_b compare.
have hm := measure_restrict_is_measure LM (U s).
have v0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm (1:R)%:E) Lv.
have w0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm (1:R)%:E) Lw.
have [_ [meas_B [_ [volume_O [_ [volume_B _]]]]]] := @mk2_9_22_base_ball_data R k s X0 s0.
have meas_good := measure_measurable_intersection LM meas_B meas_X.
have good_B : good `<=` B m s by move=> x [].
have good_X : good `<=` X0 by move=> x [].
have finite_good : (Leb good < +oo)%E.
  apply: le_lt_trans (@measure_mono R (X m) Leb LM _ _ good_B) _.
  by rewrite volume_B volume_O ltry.
have Lh := @mk2_9_22_matching_height_ltwo R m l Q good f v s Lambda Q0 s0 Lambda_Q
  (subset_trans good_B s2) meas_good finite_good
  (metric_lipschitz_bound_restrict good_X lip_f)
  (metric_lipschitz_bound_restrict (subset_trans good_B s2) lip_v).
rewrite -(@finite_total_scalar_lp_norm_exact R (X m) (measure_restrict Leb good)
  (measure_restrict_is_measure LM good) _ height Lh) in height_bound.
have C40 : 0 <= C4 := mulr_ge0 (ltW (@menne2012_5_7_8_height_constant_positive R m)) (ler0n R Q).
have C50 : 0 <= C5 := mulr_ge0 (mulr_ge0 (ler0n R 4) (ler0n R Q))
  (@mk2_9_22_interpolation_constant_nonnegative R m).
have exp0 : 0 <= (6:R)^+m := exprn_ge0 m (ler0n R 6).
have lambda_ge : 0 <= lambda := le_trans (mulr_ge0 (addr_ge0 exp0 ler01) (ltW eps0)) lower.
have mass_cap : (0 <= holes <= (lambda*s^+m)%:E)%E.
  rewrite (measure_nonnegative LM).
  apply: le_trans hole_mass _; rewrite lee_fin.
  have compare_lambda : (6:R)^+m*eps <= lambda.
    apply: le_trans _ lower.
    by rewrite mulrDl lerDl mul1r ltW.
  exact (@ler_wpM2r R (s^+m) (exprn_ge0 m (ltW s0)) _ _ compare_lambda).
have psi_range : 0 <= fine (psi P) <= xi.
  by rewrite (fine_ge0 (extended_positive_power_nonnegative _ _)); exact: psi_bound P tangent.
have squared : len^+2 <= C2*s^+m*xi^+2 by rewrite len_eq.
have neg_fin : Neg b S \is a fin_num by rewrite (ge0_fin_numE (andP finite_neg).1) (andP finite_neg).2.
have defect_bound := defect S act.
rewrite (esym (fineK neg_fin)) -EFinM lee_fin in defect_bound.
split; first exact len0.
split; first exact squared.
exact (@mk2_9_24_height_from_comparison_norms R m s lambda xi C1 C2 C3 C4 C5 C6 phi holes
  (Rlp good 2 height) (fine (psi P)) (Rlp (U r) 2 (Diff D (Du b w))) len (fine (Neg b S)) (Rlp (U s) 1 (e v))
  (Rlp (U s) 1 (e w)) (ltn0Sn k) s0 lambda_ge xi0 C10 C20 C40 C50 C60 mass_cap omitted
  psi_range grad0 len0 v0 w0 height_bound interpolate grad_bound squared defect_bound means_s means_w).
Qed.

End DecayHeightLocalComparison.
